"""Coletor de syslog do Phantom.

Roda num processo separado, iniciado e vigiado pelo app.py (se cair, o Phantom continua e o app.py sobe de novo).
- Recebe syslog por UDP (porta PHANTOM_SYSLOG_PORTA, padrão 514).
- Grava TUDO no arquivo de texto do dia: DATA_DIR/syslog/bruto/syslog-AAAA-MM-DD.log (dias anteriores viram .gz).
- Passa cada linha pelas regras (tabela syslog_regras do banco do Phantom). O que bate vira evento em
  DATA_DIR/syslog/syslog.db (banco próprio, separado do banco do Phantom), junto com contadores por minuto.
- Gravação em lote a cada 1 s. Retenção e limite de disco aplicados a cada 10 min.
Só biblioteca padrão do Python.
"""
import asyncio
import base64
import gzip
import json
import os
import re
import shutil
import socket
import sqlite3
import sys
import time
import ssl
import urllib.error
import urllib.request
from collections import defaultdict
from datetime import datetime, timedelta, timezone
from pathlib import Path

try:  # horário de São Paulo mesmo com o servidor em UTC (o Phantom mostra tudo nesse fuso)
    from zoneinfo import ZoneInfo
    FUSO = ZoneInfo(os.environ.get("TZ") or "America/Sao_Paulo")
except Exception:
    FUSO = None


def agora_dt(t=None):
    d = datetime.fromtimestamp(time.time() if t is None else t, FUSO)
    return d.replace(tzinfo=None)

DATA = Path(os.environ.get("DATA_DIR", "/data"))
DB_MAIN = DATA / "phantom.db"
DIR = DATA / "syslog"
BRUTO = DIR / "bruto"
DB_SYS = DIR / "syslog.db"
PORTA = int(os.environ.get("PHANTOM_SYSLOG_PORTA") or 514)
SEV_TXT = ["EMERG", "ALERT", "CRIT", "ERR", "WARN", "NOTICE", "INFO", "DEBUG"]
PRI_RE = re.compile(r"^<(\d{1,3})>")
DO_PHANTOM = re.compile(r"\sphantom(:|\s-\s)|\[phantom@32473")
HOST_RE = (  # hostname que o próprio equipamento manda dentro da mensagem
    (re.compile(r"^\d+: ([A-Za-z0-9._-]{1,64}): \*?[A-Z][a-z]{2} +\d+ "), 1),   # Cisco IOS com logging origin-id hostname
    (re.compile(r"^[A-Z][a-z]{2} +\d+ \d\d:\d\d:\d\d ([A-Za-z0-9._:-]{1,64}) "), 1),  # RFC 3164 (Junos e outros)
    (re.compile(r"^\d (\S+) ([A-Za-z0-9._:-]{1,64}) "), 2),                      # RFC 5424
)
CAB_RES = (  # cabeçalho da mensagem -> (hostname, texto depois do cabeçalho)
    (re.compile(r"^\d+: ([A-Za-z0-9._-]{1,64}): \*?[A-Z][a-z]{2} +\d+ [\d:.]+(?: [A-Z]{2,5})?: ?(.*)$"), 1, 2),       # IOS com origin-id
    (re.compile(r"^\d+: \*?[A-Z][a-z]{2} +\d+ [\d:.]+(?: [A-Z]{2,5})?: ?(.*)$"), 0, 1),                              # IOS sem hostname
    (re.compile(r"^[A-Z][a-z]{2} +\d+ \d\d:\d\d:\d\d ([A-Za-z0-9._:-]{1,64}) [^\s:\[]+(?:\[\d+\])?: ?(.*)$"), 1, 2),  # RFC 3164
    (re.compile(r"^\d \S+ ([A-Za-z0-9._:-]{1,64}) \S+ \S+ \S+ (?:-|\[.*?\]) ?(.*)$"), 1, 2),                     # RFC 5424
)
TAG_RES = (re.compile(r"^(%[A-Z0-9_]+-\d-[A-Z0-9_]+)"), re.compile(r"^([A-Z][A-Z0-9]*_[A-Z0-9_]+):"))
SEV_ORD = {n.lower(): i for i, n in enumerate(SEV_TXT)}  # emerg=0 ... debug=7
FACILIDADES = ["kern", "user", "mail", "daemon", "auth", "syslog", "lpr", "news", "uucp", "cron", "authpriv", "ftp", "ntp", "audit",
               "alert", "clock"] + [f"local{i}" for i in range(8)]
COND_CAMPOS = ("hostname", "nome", "equipamento", "ip", "fabricante", "facility", "severidade", "codigo", "mensagem", "campo")
FABS = ("cisco", "juniper", "outro")
COND_OPS = ("contem", "nao_contem", "igual", "diferente", "comeca", "regex", "pelo_menos")
META = re.compile(r"[\\^$.|?*+()\[\]{}]")


def log(msg):
    print(f"{agora_dt():%Y-%m-%d %H:%M:%S} coletor: {msg}", flush=True)


def conectar_sys():
    c = sqlite3.connect(DB_SYS, timeout=10)
    c.execute("PRAGMA journal_mode=WAL")
    c.execute("PRAGMA synchronous=NORMAL")
    return c


def preparar():
    BRUTO.mkdir(parents=True, exist_ok=True)
    with conectar_sys() as c:
        c.executescript("""
        CREATE TABLE IF NOT EXISTS eventos(
          id INTEGER PRIMARY KEY, quando TEXT NOT NULL, ip TEXT, equipamento TEXT, regra_id INTEGER, regra TEXT,
          fabricante TEXT, sev TEXT, alerta INTEGER DEFAULT 0, campos TEXT, linha TEXT);
        CREATE INDEX IF NOT EXISTS ev_quando ON eventos(quando);
        CREATE INDEX IF NOT EXISTS ev_regra ON eventos(regra_id, quando);
        CREATE TABLE IF NOT EXISTS minutos(
          minuto TEXT NOT NULL, ip TEXT NOT NULL, sev INTEGER NOT NULL, n INTEGER NOT NULL DEFAULT 0,
          PRIMARY KEY(minuto, ip, sev));
        CREATE TABLE IF NOT EXISTS estado(chave TEXT PRIMARY KEY, valor TEXT);
        CREATE TABLE IF NOT EXISTS equipamentos(
          host TEXT NOT NULL, ip TEXT NOT NULL, primeiro TEXT, ultimo TEXT, n INTEGER NOT NULL DEFAULT 0,
          PRIMARY KEY(host, ip));
        """)


def ler_main(sql, args=()):
    """Leitura rápida do banco do Phantom, só leitura."""
    try:
        c = sqlite3.connect(f"file:{DB_MAIN}?mode=ro", uri=True, timeout=5)
        c.row_factory = sqlite3.Row
        try:
            return [dict(r) for r in c.execute(sql, args)]
        finally:
            c.close()
    except sqlite3.Error as ex:
        log(f"não li o banco do Phantom: {ex}")
        return None


def gatilho(padrao):
    """Trecho literal inicial do padrão: testado com 'in' antes da regex (bem mais rápido)."""
    lit, i = [], 0
    while i < len(padrao):
        ch = padrao[i]
        if ch == "\\" and i + 1 < len(padrao) and not padrao[i + 1].isalnum():
            lit.append(padrao[i + 1]); i += 2; continue
        if META.match(ch):
            break
        lit.append(ch); i += 1
    s = "".join(lit)
    if i < len(padrao) and padrao[i] in "?*{" and s:  # quantificador vale para o último caractere
        s = s[:-1]
    return s if len(s) >= 4 else ""


def compilar(padrao):
    return re.compile(re.sub(r"\(\?<([A-Za-z_][A-Za-z0-9_]*)>", r"(?P<\1>", padrao))


def separar(corpo):
    """(hostname que o equipamento mandou, código da mensagem como %LINK-3-UPDOWN ou SNMP_TRAP_LINK_DOWN)."""
    host, resto = "", corpo
    for rx, gh, gm in CAB_RES:
        m = rx.match(corpo)
        if m:
            host = m.group(gh) if gh and m.group(gh) != "-" else ""
            resto = m.group(gm)
            break
    else:
        for rx, g in HOST_RE:
            m = rx.match(corpo)
            if m:
                host = m.group(g) if m.group(g) != "-" else ""
                break
    codigo = ""
    for rx in TAG_RES:
        m = rx.match(resto)
        if m:
            codigo = m.group(1)
            break
    return host, codigo


def fabricante_de(codigo, fab_cad):
    """Fabricante: o cadastrado no circuito; sem cadastro, pelo formato da mensagem (%XXX-N-YYY = Cisco, TAG_EM_MAIUSCULAS = Junos)."""
    if fab_cad:
        return "cisco" if fab_cad.startswith("cisco") else "juniper" if fab_cad.startswith("juniper") else "outro"
    if codigo.startswith("%"):
        return "cisco"
    return "juniper" if codigo else "outro"


def mensagem_campos(corpo, ip, nome, sev_sys, fac=None, fab_cad=""):
    """Valores que as condições das regras enxergam."""
    host, codigo = separar(corpo)
    return {"hostname": [host], "nome": [nome], "equipamento": [x for x in (host, nome) if x] or [ip], "ip": [ip],
            "fabricante": [fabricante_de(codigo, fab_cad)], "facility": [FACILIDADES[fac] if fac is not None and 0 <= fac < 24 else ""],
            "severidade": [SEV_TXT[sev_sys].lower()], "codigo": [codigo], "mensagem": [corpo], "_host": host, "_codigo": codigo}


def _hm(v):
    h, m = str(v or "").split(":")
    h, m = int(h), int(m)
    if not (0 <= h <= 23 and 0 <= m <= 59):
        raise ValueError
    return h * 60 + m


def horario_preparar(h):
    """{modo: sempre|somente|exceto, dias: [0=seg..6=dom], de: HH:MM, ate: HH:MM} -> tupla pronta (ou None = sempre)."""
    if isinstance(h, str):
        try:
            h = json.loads(h) if h.strip() else {}
        except ValueError:
            h = {}
    h = h or {}
    modo = h.get("modo") or "sempre"
    if modo == "sempre":
        return None
    if modo not in ("somente", "exceto"):
        raise ValueError("horário: modo inválido")
    dias = {int(d) for d in (h.get("dias") or []) if str(d).isdigit() and 0 <= int(d) <= 6}
    if not dias:
        raise ValueError("horário: escolha pelo menos um dia")
    try:
        de, ate = _hm(h.get("de")), _hm(h.get("ate"))
    except (ValueError, TypeError):
        raise ValueError("horário: use HH:MM em De e Até")
    return modo, dias, de, ate


def no_horario(hor, quando):
    modo, dias, de, ate = hor
    m = quando.hour * 60 + quando.minute
    if de <= ate:
        dentro = quando.weekday() in dias and de <= m <= ate
    else:  # atravessa a meia-noite (ex.: 22:00 até 06:00): a parte da madrugada pertence ao dia anterior
        dentro = (quando.weekday() in dias and m >= de) or (((quando.weekday() - 1) % 7) in dias and m <= ate)
    return dentro if modo == "somente" else not dentro


def regra_preparar(r):
    """Linha de syslog_regras -> regra pronta para avaliar. Regra antiga (só padrao) vira uma condição regex."""
    try:
        conds = json.loads(r.get("condicoes") or "[]")
    except ValueError:
        conds = []
    extrair = (r.get("extrair") or "").strip()
    if not conds and (r.get("padrao") or "").strip():
        conds = [{"campo": "mensagem", "op": "regex", "valor": r["padrao"]}]
        if not extrair and "(?<" in r["padrao"]:
            extrair = r["padrao"]
    prep = []
    for c in conds:
        campo, op = c.get("campo"), c.get("op")
        vals = c.get("valores") if isinstance(c.get("valores"), list) else [c.get("valor")]
        vals = [str(v).strip() for v in vals if str(v if v is not None else "").strip()]
        chave = str(c.get("chave") or "").strip()
        if campo not in COND_CAMPOS or op not in COND_OPS:
            raise ValueError(f"condição inválida: {campo} {op}")
        if not vals:
            raise ValueError("condição sem valor")
        if campo == "campo" and not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", chave):
            raise ValueError("condição de campo extraído sem o nome do campo")
        if op == "regex":
            prep.append((campo, op, [compilar(v) for v in vals], chave))
        elif op == "pelo_menos":
            if vals[0].lower() not in SEV_ORD:
                raise ValueError(f"severidade inválida: {vals[0]}")
            prep.append((campo, op, SEV_ORD[vals[0].lower()], chave))
        else:
            prep.append((campo, op, [v.lower() for v in vals], chave))
    if not prep:
        raise ValueError("regra sem condição")
    return {**r, "conds": prep, "modo": "qualquer" if r.get("modo") == "qualquer" else "todas",
            "ext": compilar(extrair) if extrair else None, "hor": horario_preparar(r.get("horario") or ""),
            "usa_campo": any(c[0] == "campo" for c in prep)}


def cond_ok(campo, op, v, msg, chave="", campos=None):
    vals = [(campos or {}).get(chave, "")] if campo == "campo" else msg[campo]
    if op == "regex":
        return any(rx.search(x) for rx in v for x in vals)
    if op == "pelo_menos":
        return SEV_ORD.get(vals[0], 6) <= v
    low = [x.lower() for x in vals]
    if op == "contem":
        return any(a in x for a in v for x in low)
    if op == "nao_contem":
        return not any(a in x for a in v for x in low)
    if op == "igual":
        return any(x in v for x in low)
    if op == "diferente":
        return not any(x in v for x in low)
    return any(x.startswith(a) for a in v for x in low)  # comeca


def _extrair(p, msg):
    if not p["ext"]:
        return {}
    m = p["ext"].search(msg["mensagem"][0])
    return {k: v for k, v in m.groupdict().items() if v is not None} if m else {}


def regra_avaliar(p, msg, quando=None):
    """(bateu, campos extraídos). quando: horário de chegada (para a janela de horário da regra)."""
    if p["hor"] and not no_horario(p["hor"], quando or agora_dt()):
        return False, {}
    campos = _extrair(p, msg) if p["usa_campo"] else None
    teste = (cond_ok(c, o, v, msg, k, campos) for c, o, v, k in p["conds"])
    if not (any(teste) if p["modo"] == "qualquer" else all(teste)):
        return False, {}
    return True, campos if campos is not None else _extrair(p, msg)


def regra_detalhes(p, msg, quando=None):
    """Para a tela de teste: resultado de cada condição, horário e campos."""
    campos = _extrair(p, msg)
    conds = [cond_ok(c, o, v, msg, k, campos) for c, o, v, k in p["conds"]]
    no_hor = not p["hor"] or no_horario(p["hor"], quando or agora_dt())
    bateu = no_hor and (any(conds) if p["modo"] == "qualquer" else all(conds))
    return {"bateu": bateu, "condicoes": conds, "no_horario": no_hor, "campos": campos if bateu else {}}


GL_CAMPOS = ["timestamp", "source", "message", "full_message", "level", "facility", "facility_num", "gl2_remote_ip", "gl2_message_id"]
GL_SOBREPOR = 120   # segundos relidos a cada ciclo (atraso de indexação do Graylog)
GL_TAMANHO = 1000
GL_PAGINAS = 10
GL_INTERVALO = 30   # segundos entre buscas no Graylog


def ler_sys_estado(chave):
    try:
        with conectar_sys() as c:
            r = c.execute("SELECT valor FROM estado WHERE chave=?", (chave,)).fetchone()
            return r[0] if r else ""
    except sqlite3.Error:
        return ""


def gl_epoch(ts):
    try:
        d = datetime.fromisoformat(str(ts).replace("Z", "+00:00"))
        return (d if d.tzinfo else d.replace(tzinfo=timezone.utc)).timestamp()
    except ValueError:
        return None


def gl_ip(row):
    return str(row.get("gl2_remote_ip") or "").strip() or str(row.get("source") or "").strip().rstrip(":") or "0.0.0.0"


def gl_texto(row):
    """Mensagem do Graylog -> texto de syslog como o equipamento mandou (com <PRI>), para passar pelo mesmo caminho do UDP."""
    cheio = str(row.get("full_message") or "").strip()
    if re.match(r"^<\d{1,3}>", cheio):
        return cheio
    try:
        sev = int(row.get("level")) & 7
    except (TypeError, ValueError):
        sev = 6
    fac = row.get("facility_num")
    if fac in (None, ""):
        f = str(row.get("facility") or "").strip().lower()
        fac = FACILIDADES.index(f) if f in FACILIDADES else 1
    try:
        pri = int(fac) * 8 + sev
    except (TypeError, ValueError):
        pri = 8 + sev
    if cheio:
        return f"<{pri}>{cheio}"
    host = str(row.get("source") or "").strip().rstrip(":")
    msg = str(row.get("message") or "")
    m = re.match(r"^(\*?[A-Z][a-z]{2} +\d+ [\d:.]+(?: [A-Z]{2,5})?): (.*)$", msg)
    if m and host:  # Cisco sem a mensagem original: remonta no formato IOS com origin-id
        return f"<{pri}>0: {host}: {m.group(1)}: {m.group(2)}"
    if host:  # demais (Junos etc.): remonta no formato RFC 3164 "Mmm dd HH:MM:SS host processo[pid]: msg"
        t = gl_epoch(row.get("timestamp")) or time.time()
        ts = datetime.fromtimestamp(t, FUSO).strftime("%b %d %H:%M:%S")
        return f"<{pri}>{ts} {msg if msg.startswith(host + ' ') else host + ' ' + msg}"
    return f"<{pri}>{msg}"


class Coletor(asyncio.DatagramProtocol):
    def __init__(self):
        self.bruto, self.eventos, self.cont = [], [], defaultdict(int)
        self.hosts = {}  # (hostname ou "", ip) -> [quantidade, último horário]
        self.regras, self.nomes, self.fabs, self.ignorar_phantom = [], {}, {}, True
        self.recebidas = 0
        self.dia_arq, self.arq = None, None
        self.inicio = time.time()
        self.gl = {}  # configuração do Graylog (do banco do Phantom)
        self.gl_vistos = {}  # id da mensagem -> horário (evita importar duas vezes na sobreposição)
        self.gl_cursor, self.gl_importadas, self.gl_erro, self.gl_ultima = None, 0, "", 0.0
        salvo = ler_sys_estado("gl_cursor")  # continua de onde parou se o coletor reiniciar
        self.gl_piso = 0.0  # depois de reiniciar: nada com horário até aqui (já foi importado antes)
        if salvo:
            self.gl_cursor = max(float(salvo), time.time() - 86400)  # no máximo 24 h de atraso para recuperar
            self.gl_piso = self.gl_cursor

    # ---------- configuração (lida do banco do Phantom)
    def recarregar(self):
        rs = ler_main("SELECT id, nome, fabricante, padrao, sev, alerta, modo, condicoes, extrair, horario FROM syslog_regras WHERE ativo=1 ORDER BY id")
        if rs is None:
            rs = ler_main("SELECT id, nome, fabricante, padrao, sev, alerta, modo, condicoes, extrair FROM syslog_regras WHERE ativo=1 ORDER BY id")
        if rs is None:  # banco do Phantom ainda sem as colunas novas
            rs = ler_main("SELECT id, nome, fabricante, padrao, sev, alerta FROM syslog_regras WHERE ativo=1 ORDER BY id")
        if rs is not None:
            novas = []
            for r in rs:
                try:
                    novas.append(regra_preparar(r))
                except (re.error, ValueError) as ex:
                    log(f"regra {r['id']} inválida, ignorada: {ex}")
            self.regras = novas
        cfgs = ler_main("SELECT chave, valor FROM config WHERE chave LIKE 'syslog_rx_%'")
        if cfgs is not None:
            d = {x["chave"]: x["valor"] for x in cfgs}
            self.ignorar_phantom = d.get("syslog_rx_ignorar_phantom", "1") == "1"
        eq = ler_main("SELECT host, equipamento, nome, fabricante FROM circuitos")
        if eq is not None:
            nomes, fabs = {}, {}
            for e in eq:
                ip = (e["host"] or "").split(":")[0].strip()
                if ip and (e["equipamento"] or "").strip():
                    nomes.setdefault(ip, e["equipamento"].strip())
                if ip and e["fabricante"]:
                    fabs.setdefault(ip, e["fabricante"])
            self.nomes, self.fabs = nomes, fabs
        gl = ler_main("SELECT chave, valor FROM config WHERE chave LIKE 'graylog_%'")
        if gl is not None:
            self.gl = {x["chave"]: x["valor"] for x in gl}

    # ---------- recepção
    def datagram_received(self, dados, origem):
        ip = origem[0]
        if ip.startswith("::ffff:"):
            ip = ip[7:]
        self.processar(dados.decode("utf-8", "replace"), ip, time.time())

    def processar(self, txt, ip, agora):
        """Uma mensagem de syslog (recebida por UDP ou importada do Graylog) -> bruto, contadores, equipamentos e regras."""
        txt = txt.strip().replace("\r", " ").replace("\n", " ")
        if not txt:
            return
        if self.ignorar_phantom and DO_PHANTOM.search(txt):
            return
        self.recebidas += 1
        m = PRI_RE.match(txt)
        sev_sys = int(m.group(1)) & 7 if m else 6
        corpo = txt[m.end():].lstrip() if m else txt
        ts = agora_dt(agora)
        equip = self.nomes.get(ip, "")
        self.bruto.append(f"{ts:%Y-%m-%d %H:%M:%S} {ip} {equip or '-'} {SEV_TXT[sev_sys]} {corpo}\n")
        self.cont[(f"{ts:%Y-%m-%d %H:%M}", ip, sev_sys)] += 1
        msg = mensagem_campos(corpo, ip, equip, sev_sys, (int(m.group(1)) >> 3) if m else None, self.fabs.get(ip, ""))
        host = msg["_host"]
        h = self.hosts.get((host, ip))
        if h:
            h[0] += 1; h[1] = ts
        else:
            self.hosts[(host, ip)] = [1, ts]
        for r in self.regras:
            bateu, campos = regra_avaliar(r, msg, ts)
            if bateu:
                self.eventos.append((f"{ts:%Y-%m-%d %H:%M:%S}", ip, equip or host, r["id"], r["nome"], r["fabricante"], r["sev"],
                                     int(r["alerta"] or 0), json.dumps(campos, ensure_ascii=False), corpo[:2000]))
                break

    # ---------- gravação em lote
    def descarregar(self):
        bruto, self.bruto = self.bruto, []
        eventos, self.eventos = self.eventos, []
        cont, self.cont = self.cont, defaultdict(int)
        hosts, self.hosts = self.hosts, {}
        if bruto:
            hoje = agora_dt().strftime("%Y-%m-%d")
            if self.dia_arq != hoje or self.arq is None:
                if self.arq:
                    self.arq.close()
                self.arq = open(BRUTO / f"syslog-{hoje}.log", "a", encoding="utf-8", buffering=1 << 16)
                self.dia_arq = hoje
            self.arq.writelines(bruto)
            self.arq.flush()
        with conectar_sys() as c:
            if eventos:
                c.executemany("INSERT INTO eventos(quando, ip, equipamento, regra_id, regra, fabricante, sev, alerta, campos, linha) "
                              "VALUES(?,?,?,?,?,?,?,?,?,?)", eventos)
            if cont:
                c.executemany("INSERT INTO minutos(minuto, ip, sev, n) VALUES(?,?,?,?) ON CONFLICT(minuto, ip, sev) DO UPDATE SET n = n + excluded.n",
                              [(k[0], k[1], k[2], n) for k, n in cont.items()])
            if hosts:
                c.executemany("INSERT INTO equipamentos(host, ip, primeiro, ultimo, n) VALUES(?,?,?,?,?) "
                              "ON CONFLICT(host, ip) DO UPDATE SET ultimo=excluded.ultimo, n=n+excluded.n",
                              [(k[0], k[1], f"{v[1]:%Y-%m-%d %H:%M:%S}", f"{v[1]:%Y-%m-%d %H:%M:%S}", v[0]) for k, v in hosts.items()])
            c.executemany("INSERT INTO estado(chave, valor) VALUES(?,?) ON CONFLICT(chave) DO UPDATE SET valor=excluded.valor",
                          [("batimento", str(time.time())), ("pid", str(os.getpid())), ("porta", str(PORTA)),
                           ("inicio", str(self.inicio)), ("recebidas", str(self.recebidas)), ("regras", str(len(self.regras))),
                           ("gl_cursor", f"{self.gl_cursor:.3f}" if self.gl_cursor else ""), ("gl_importadas", str(self.gl_importadas)),
                           ("gl_erro", self.gl_erro), ("gl_ultima", f"{self.gl_ultima:.0f}")])

    # ---------- importação do Graylog (o Phantom busca lá e trata como syslog recebido)
    def gl_importando(self):
        g = self.gl
        return g.get("graylog_importar") == "1" and bool((g.get("graylog_url") or "").strip()) and bool(os.environ.get("PHANTOM_GRAYLOG_TOKEN", "").strip())

    def gl_buscar(self, de, ate, pagina, tamanho):
        g = self.gl
        url = (g.get("graylog_url") or "").strip().rstrip("/")
        tok = os.environ.get("PHANTOM_GRAYLOG_TOKEN", "").strip()
        iso = lambda t: datetime.fromtimestamp(t, timezone.utc).strftime("%Y-%m-%dT%H:%M:%S.") + f"{int(t * 1000) % 1000:03d}Z"
        corpo = {"query": (g.get("graylog_filtro") or "").strip() or "*", "fields": GL_CAMPOS, "size": tamanho, "from": pagina * tamanho,
                 "timerange": {"type": "absolute", "from": iso(de), "to": iso(ate)}, "sort": "timestamp", "sort_order": "asc"}
        streams = [x.strip() for x in (g.get("graylog_streams") or "").split(",") if x.strip()]
        if streams:
            corpo["streams"] = streams
        r = urllib.request.Request(url + "/api/search/messages", data=json.dumps(corpo).encode(), method="POST", headers={
            "Accept": "application/json", "Content-Type": "application/json", "X-Requested-By": "phantom",
            "Authorization": "Basic " + base64.b64encode(f"{tok}:token".encode()).decode()})
        ctx = None if g.get("graylog_tls", "1") == "1" else ssl._create_unverified_context()
        with urllib.request.urlopen(r, timeout=25, context=ctx) as resp:
            d = json.loads(resp.read().decode("utf-8", "replace"))
        cols = [c.get("field") or c.get("name") for c in d.get("schema", [])]
        return [dict(zip(cols, x)) for x in d.get("datarows", [])]

    def gl_ciclo(self):
        """Roda numa thread: busca no Graylog o que chegou desde o último ciclo e devolve [(texto, ip, epoch)] para processar."""
        agora = time.time()
        if self.gl_cursor is None:
            self.gl_cursor = agora - 60  # primeira vez: começa do último minuto, sem puxar histórico
        de, ate = self.gl_cursor - GL_SOBREPOR, agora - 2  # sobrepõe um pouco: o Graylog indexa com atraso
        novas, maior = [], self.gl_cursor
        for pagina in range(GL_PAGINAS):
            rows = self.gl_buscar(de, ate, pagina, GL_TAMANHO)
            for row in rows:
                t = gl_epoch(row.get("timestamp"))
                chave = str(row.get("gl2_message_id") or "") or f"{row.get('timestamp')}|{row.get('source')}|{row.get('message')}"
                if t is None or chave in self.gl_vistos or t <= self.gl_piso:
                    continue
                self.gl_vistos[chave] = t
                maior = max(maior, t)
                novas.append((gl_texto(row), gl_ip(row), t))
            if len(rows) < GL_TAMANHO:
                break
        else:
            log(f"Graylog: mais de {GL_PAGINAS * GL_TAMANHO} mensagens num ciclo; o resto vem no próximo")
        self.gl_cursor = maior
        corte = self.gl_cursor - GL_SOBREPOR - 60
        self.gl_vistos = {k: v for k, v in self.gl_vistos.items() if v >= corte}
        return novas

    # ---------- retenção e disco
    def manutencao(self):
        cfgs = ler_main("SELECT chave, valor FROM config WHERE chave LIKE 'syslog_rx_%'") or []
        d = {x["chave"]: x["valor"] for x in cfgs}
        dias_bruto = max(1, int(d.get("syslog_rx_dias_bruto") or 7))
        dias_ev = max(1, int(d.get("syslog_rx_dias_eventos") or 90))
        livre_gb = max(1, int(d.get("syslog_rx_livre_gb") or 10))
        hoje = agora_dt().strftime("%Y-%m-%d")
        for f in sorted(BRUTO.glob("syslog-*.log")):  # compacta os dias anteriores
            if f.stem.endswith(hoje):
                continue
            gz = f.with_suffix(".log.gz")
            try:
                with open(f, "rb") as a, gzip.open(gz, "wb", compresslevel=6) as b:
                    shutil.copyfileobj(a, b, 1 << 20)
                f.unlink()
                log(f"compactado {f.name}")
            except OSError as ex:
                log(f"não compactei {f.name}: {ex}")
        limite = (agora_dt() - timedelta(days=dias_bruto)).strftime("%Y-%m-%d")
        for f in sorted(BRUTO.glob("syslog-*.log*")):
            dia = f.name[7:17]
            if dia < limite:
                f.unlink(missing_ok=True)
                log(f"retenção: apagado {f.name}")
        while shutil.disk_usage(DIR).free < livre_gb * 1024 ** 3:  # disco: apaga o dia mais antigo (nunca o de hoje)
            velhos = [f for f in sorted(BRUTO.glob("syslog-*.log*")) if hoje not in f.name]
            if not velhos:
                break
            velhos[0].unlink(missing_ok=True)
            log(f"espaço livre abaixo de {livre_gb} GB: apagado {velhos[0].name}")
            with conectar_sys() as c:
                c.execute("INSERT INTO estado(chave, valor) VALUES('aviso_disco', ?) ON CONFLICT(chave) DO UPDATE SET valor=excluded.valor",
                          (f"{agora_dt():%Y-%m-%d %H:%M} apaguei {velhos[0].name} por falta de espaço",))
        lim_ev = (agora_dt() - timedelta(days=dias_ev)).strftime("%Y-%m-%d")
        with conectar_sys() as c:
            c.execute("DELETE FROM eventos WHERE quando < ?", (lim_ev,))
            c.execute("DELETE FROM minutos WHERE minuto < ?", (lim_ev,))
            c.execute("DELETE FROM equipamentos WHERE ultimo < ?", (lim_ev,))


def pai_vivo():
    """O Phantom que iniciou este coletor ainda existe? (se o Phantom morrer à força, o coletor não fica órfão segurando a porta)"""
    try:
        pid = int(os.environ.get("PHANTOM_PAI_PID") or 0)
    except ValueError:
        return True
    if pid <= 0:
        return True
    if os.name == "nt":
        import ctypes
        k = ctypes.windll.kernel32
        h = k.OpenProcess(0x1000, False, pid)  # PROCESS_QUERY_LIMITED_INFORMATION
        if not h:
            return False
        cod = ctypes.c_ulong()
        ok = k.GetExitCodeProcess(h, ctypes.byref(cod))
        k.CloseHandle(h)
        return bool(ok) and cod.value == 259  # STILL_ACTIVE
    if os.getppid() != pid:
        return False
    try:
        os.kill(pid, 0)
        return True
    except OSError:
        return False


async def principal():
    preparar()
    col = Coletor()
    col.recarregar()
    laco = asyncio.get_running_loop()
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 8 * 1024 * 1024)  # aguenta as rajadas de um incidente
    except OSError:
        pass
    s.bind(("0.0.0.0", PORTA))
    await laco.create_datagram_endpoint(lambda: col, sock=s)
    log(f"escutando UDP {PORTA} · {len(col.regras)} regra(s) ligada(s)")
    n = 0
    while True:
        await asyncio.sleep(1)
        n += 1
        try:
            col.descarregar()
        except Exception as ex:
            log(f"falha ao gravar: {ex}")
        if n % 10 == 0:
            col.recarregar()
        if n % 5 == 0 and not pai_vivo():
            try:
                col.descarregar()
            except Exception:
                pass
            log("o Phantom que iniciou o coletor não está mais rodando: encerrando")
            return
        if n % GL_INTERVALO == 3 and col.gl_importando():
            try:
                novas = await laco.run_in_executor(None, col.gl_ciclo)
                for texto, ip, t in novas:
                    col.processar(texto, ip, t)
                col.gl_importadas += len(novas)
                col.gl_erro, col.gl_ultima = "", time.time()
            except (urllib.error.URLError, OSError, ValueError) as ex:
                col.gl_erro = f"{agora_dt():%H:%M:%S} {getattr(ex, 'reason', ex)}"
                log(f"Graylog: {col.gl_erro}")
        elif n % GL_INTERVALO == 3 and col.gl_cursor is not None and not col.gl_importando():
            col.gl_cursor = None  # desligou: ao religar começa do último minuto
        if n % 600 == 5:
            try:
                await laco.run_in_executor(None, col.manutencao)
            except Exception as ex:
                log(f"falha na manutenção: {ex}")


if __name__ == "__main__":
    try:
        asyncio.run(principal())
    except OSError as ex:
        log(f"não consegui abrir a porta UDP {PORTA}: {ex}")
        sys.exit(2)
    except KeyboardInterrupt:
        pass
