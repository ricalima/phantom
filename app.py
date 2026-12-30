"""Phantom — plataforma de gerência de equipamentos de rede.

Módulo atual: Painel de Links (cadastro de circuitos por grupo, comutação ativo/standby
com autorização por senha e montador de comandos por fabricante).

Execução: sempre real — conecta por SSH (Netmiko) e executa a sequência cadastrada.
(O modo simulação e a variável PHANTOM_MODO foram removidos em 2026-12-15; se ainda existir no .env, é ignorada.)

Acesso: TACACS+ (Cisco ISE), configurado em Administração › Autenticação, ou usuário local de emergência.
Quem entra pelo ISE NÃO vira conta no Phantom: a sessão guarda só login e perfil. Perfil pelo priv-lvl
devolvido pelo ISE (service=shell): 15 = admin, 7–14 = operador, abaixo = leitura.
Na primeira vez (sem usuários) a tela pede para criar o administrador local.
Comutação com TACACS ligado: a pessoa digita o usuário/senha de rede dela; o Phantom valida no TACACS e faz
o SSH com essa credencial (o ISE registra o AAA de quem executou). A senha não é gravada.
Chave do TACACS só no .env: PHANTOM_TACACS_CHAVE.

Segredos só no .env: SSH_USUARIO / SSH_SENHA / SSH_ENABLE
(e, opcional, por fabricante: SSH_USUARIO_JUNIPER, SSH_SENHA_CISCO_IOS ...).
"""
import contextvars
import hashlib
import hmac
import secrets
import json
import math
import os
import re
import sqlite3
import threading
import time
import atexit
import gzip
import sys
import base64
import io
import queue
import socket
import ssl
import csv
import urllib.error
import urllib.parse
import urllib.request
from contextlib import closing
from datetime import datetime, timedelta, timezone
from zoneinfo import ZoneInfo
from pathlib import Path

import uvicorn
from starlette.applications import Starlette
from starlette.concurrency import run_in_threadpool
from starlette.middleware import Middleware
from starlette.middleware.base import BaseHTTPMiddleware
from starlette.requests import Request
from starlette.responses import FileResponse, JSONResponse, Response
from starlette.routing import Mount, Route
from starlette.staticfiles import StaticFiles

BASE = Path(__file__).parent
DATA = Path(os.environ.get("DATA_DIR", "/data"))
DATA.mkdir(parents=True, exist_ok=True)
DB = DATA / "phantom.db"
PORTA = int(os.environ.get("PORTA", "8797"))
REAL = True  # modo simulação removido (2026-12-15): tudo roda de verdade no equipamento
SESSAO_HORAS = int(os.environ.get("PHANTOM_SESSAO_HORAS", "12"))
COOKIE = "phantom_sessao"
PERFIS = ("admin", "operador", "leitura")

# ---------------------------------------------------------------- fabricantes
FABRICANTES = {
    "cisco_ios": {
        "label": "Cisco", "netmiko": "cisco_ios", "exemplo_if": "GigabitEthernet0/0/1",
        "padrao": ["configure terminal", "interface {interface}", "shutdown", "no shutdown", "end",
                   "write memory", "copy running-config startup-config", "show interfaces {interface} status",
                   "show ip interface brief"],
        "desligar": ["configure terminal", "interface {interface}", "shutdown", "end", "write memory"],
        "religar": ["configure terminal", "interface {interface}", "no shutdown", "end", "write memory"],
    },
    "juniper": {
        "label": "Juniper", "netmiko": "juniper_junos", "exemplo_if": "xe-0/0/1",
        "padrao": ["configure", "set interfaces {interface} disable", "delete interfaces {interface} disable",
                   "commit", "commit confirmed 5", 'commit comment "phantom"', "rollback 0", "exit",
                   "show interfaces {interface} terse"],
        "desligar": ["configure", "set interfaces {interface} disable", 'commit comment "phantom: desliga {nome}"', "exit"],
        "religar": ["configure", "delete interfaces {interface} disable", 'commit comment "phantom: religa {nome}"', "exit"],
    },
}
VARIAVEIS = ("interface", "nome", "designacao", "operadora", "vizinho")
ERROS_CLI = re.compile(r"(% ?Invalid|% ?Incomplete|% ?Ambiguous|syntax error|unknown command|error:|commit failed|"
                       r"Invalid input|not found|missing argument)", re.I)

# ---------------------------------------------------------------- banco
_db_lock = threading.Lock()
_INICIO = time.time()
_batidas = {}  # trabalhador -> {"t": epoch, "det": texto}  (Saúde do sistema)


def batida(nome, det=None):
    b = _batidas.setdefault(nome, {"t": 0, "det": ""})
    b["t"] = time.time()
    if det is not None:
        b["det"] = str(det)[:200]


def conectar():
    c = sqlite3.connect(DB, timeout=10)
    c.row_factory = sqlite3.Row
    c.execute("PRAGMA foreign_keys=ON")
    return c


def _migr_tech(c):
    """2026-12-15: show tech-support / request support information entram na Danger Zone. Quem já tem lista
    personalizada ganha as duas regras uma vez só (marca em config 'migr_tech'); se tirar depois, não voltam."""
    if c.execute("SELECT 1 FROM config WHERE chave='migr_tech'").fetchone():
        return
    r = c.execute("SELECT valor FROM config WHERE chave='cmd_bloqueios'").fetchone()
    if r and r[0]:
        try:
            regras = json.loads(r[0])
            novas = [x for x in BLOQUEIOS_PADRAO if "tech" in x["regex"] or "support" in x["regex"]]
            regras += [x for x in novas if x["regex"] not in [y.get("regex") for y in regras]]
            c.execute("UPDATE config SET valor=? WHERE chave='cmd_bloqueios'", (json.dumps(regras, ensure_ascii=False),))
        except Exception:
            pass
    c.execute("INSERT OR REPLACE INTO config(chave, valor) VALUES('migr_tech', '1')")


def iniciar_banco():
    with closing(conectar()) as c, c:
        c.execute("PRAGMA journal_mode=WAL")
        c.executescript("""
        CREATE TABLE IF NOT EXISTS grupos(
          id INTEGER PRIMARY KEY, nome TEXT NOT NULL, site TEXT DEFAULT '',
          modo TEXT NOT NULL DEFAULT 'ativo-standby', ordem INTEGER DEFAULT 0);
        CREATE TABLE IF NOT EXISTS circuitos(
          id INTEGER PRIMARY KEY, grupo_id INTEGER NOT NULL REFERENCES grupos(id) ON DELETE RESTRICT,
          nome TEXT NOT NULL, operadora TEXT DEFAULT '', designacao TEXT DEFAULT '', velocidade TEXT DEFAULT '',
          fabricante TEXT NOT NULL, host TEXT NOT NULL, porta INTEGER DEFAULT 22, equipamento TEXT DEFAULT '',
          interface TEXT NOT NULL, papel TEXT NOT NULL DEFAULT 'ativo', ligado INTEGER NOT NULL DEFAULT 1,
          cmds_desligar TEXT NOT NULL DEFAULT '[]', cmds_religar TEXT NOT NULL DEFAULT '[]',
          criado TEXT, alterado TEXT);
        CREATE TABLE IF NOT EXISTS catalogo(
          id INTEGER PRIMARY KEY, fabricante TEXT NOT NULL, cmd TEXT NOT NULL, UNIQUE(fabricante, cmd));
        CREATE TABLE IF NOT EXISTS dns_servidores(
          id INTEGER PRIMARY KEY, nome TEXT NOT NULL UNIQUE COLLATE NOCASE, host TEXT NOT NULL, criado TEXT);
        CREATE TABLE IF NOT EXISTS dns_stats_hora(
          servidor INTEGER NOT NULL, hora TEXT NOT NULL, metrica TEXT NOT NULL, valor INTEGER NOT NULL DEFAULT 0,
          PRIMARY KEY(servidor, hora, metrica));
        CREATE TABLE IF NOT EXISTS dns_stats_ultimo(
          servidor INTEGER PRIMARY KEY, quando TEXT, dados TEXT);
        CREATE TABLE IF NOT EXISTS syslog_regras(
          id INTEGER PRIMARY KEY, nome TEXT NOT NULL, fabricante TEXT NOT NULL DEFAULT 'Cisco', padrao TEXT NOT NULL,
          sev TEXT NOT NULL DEFAULT 'medio', alerta INTEGER NOT NULL DEFAULT 0, ativo INTEGER NOT NULL DEFAULT 1,
          fabrica INTEGER NOT NULL DEFAULT 0, criado TEXT, alterado TEXT);
        CREATE TABLE IF NOT EXISTS catalogo_oculto(
          fabricante TEXT NOT NULL, cmd TEXT NOT NULL, UNIQUE(fabricante, cmd));
        CREATE TABLE IF NOT EXISTS historico(
          id INTEGER PRIMARY KEY, quando TEXT NOT NULL, usuario TEXT, circuito_id INTEGER, circuito TEXT,
          grupo TEXT, acao TEXT, motivo TEXT, resultado TEXT, simulado INTEGER, saida TEXT);
        CREATE TABLE IF NOT EXISTS usuarios(
          id INTEGER PRIMARY KEY, usuario TEXT NOT NULL UNIQUE COLLATE NOCASE, nome TEXT DEFAULT '',
          senha_hash TEXT NOT NULL, perfil TEXT NOT NULL DEFAULT 'operador', ativo INTEGER NOT NULL DEFAULT 1,
          criado TEXT, ultimo_login TEXT);
        """)
        if "site" not in [r[1] for r in c.execute("PRAGMA table_info(circuitos)")]:
            c.execute("ALTER TABLE circuitos ADD COLUMN site TEXT DEFAULT ''")  # site do data center (SP2, SP4…)
        if not c.execute("SELECT 1 FROM sqlite_master WHERE name='sites'").fetchone():
            c.execute("CREATE TABLE sites(id INTEGER PRIMARY KEY, nome TEXT NOT NULL UNIQUE COLLATE NOCASE)")
            c.executemany("INSERT OR IGNORE INTO sites(nome) VALUES(?)", [("SP2",), ("SP4",)])
        c.execute("INSERT OR IGNORE INTO sites(nome) SELECT DISTINCT TRIM(site) FROM circuitos WHERE TRIM(COALESCE(site,''))<>''")
        c.execute("CREATE TABLE IF NOT EXISTS operadoras(id INTEGER PRIMARY KEY, nome TEXT NOT NULL UNIQUE COLLATE NOCASE)")
        if "tipo" not in [r[1] for r in c.execute("PRAGMA table_info(circuitos)")]:
            c.execute("ALTER TABLE circuitos ADD COLUMN tipo TEXT DEFAULT ''")  # tipo do link (Internet, L2L, DWDM…)
        _cols = [r[1] for r in c.execute("PRAGMA table_info(circuitos)")]
        for _col, _tipo in (("vizinho", "TEXT DEFAULT ''"), ("teste_tipo", "TEXT DEFAULT ''"), ("teste_cmd", "TEXT DEFAULT ''"),
                            ("teste_contem", "TEXT DEFAULT '[]'"), ("teste_nao_contem", "TEXT DEFAULT '[]'"), ("teste_resumo", "TEXT DEFAULT ''"),
                            ("teste_ok", "INTEGER"), ("teste_quando", "TEXT"), ("teste_txt", "TEXT"), ("teste_motivo", "TEXT"),
                            ("teste_saida", "TEXT"), ("teste_por", "TEXT"), ("teste_comando", "TEXT")):
            if _col not in _cols:  # teste do link (2026-12-18): configuração + último resultado
                c.execute(f"ALTER TABLE circuitos ADD COLUMN {_col} {_tipo}")
        if not c.execute("SELECT 1 FROM sqlite_master WHERE name='tipos'").fetchone():
            c.execute("CREATE TABLE tipos(id INTEGER PRIMARY KEY, nome TEXT NOT NULL UNIQUE COLLATE NOCASE)")
            c.executemany("INSERT OR IGNORE INTO tipos(nome) VALUES(?)", [("Internet",), ("L2L",), ("DWDM",)])
        c.execute("INSERT OR IGNORE INTO tipos(nome) SELECT DISTINCT TRIM(tipo) FROM circuitos WHERE TRIM(COALESCE(tipo,''))<>''")
        c.execute("INSERT OR IGNORE INTO operadoras(nome) SELECT DISTINCT TRIM(operadora) FROM circuitos WHERE TRIM(COALESCE(operadora,''))<>''")
        if not c.execute("SELECT 1 FROM sqlite_master WHERE name='api_rotas'").fetchone():  # Central de APIs
            c.execute("""CREATE TABLE api_rotas(
              id INTEGER PRIMARY KEY, slug TEXT NOT NULL UNIQUE, nome TEXT NOT NULL, descricao TEXT DEFAULT '',
              fabricante TEXT NOT NULL DEFAULT 'cisco_ios', comandos TEXT NOT NULL DEFAULT '[]', variaveis TEXT NOT NULL DEFAULT '{}',
              ativo INTEGER NOT NULL DEFAULT 1, chamadas INTEGER DEFAULT 0, ultima_chamada TEXT, criado TEXT, alterado TEXT)""")
            c.execute("INSERT INTO api_rotas(slug, nome, descricao, fabricante, comandos, variaveis, criado, alterado) VALUES(?,?,?,?,?,?,?,?)",
                      ("show-interface", "Show interface", "Exemplo: estado e contadores de uma interface.", "cisco_ios",
                       json.dumps(["show interfaces {interface}"]),
                       json.dumps({"interface": {"tipo": "interface", "exemplo": "GigabitEthernet1/0/1", "descricao": "Interface"}}), agora(), agora()))
        cols_a = [r[1] for r in c.execute("PRAGMA table_info(api_rotas)")]
        if "hosts" not in cols_a:  # equipamentos fixos da API (um ou vários) e se a chamada pode mandar outro IP
            c.execute("ALTER TABLE api_rotas ADD COLUMN hosts TEXT NOT NULL DEFAULT '[]'")
            c.execute("ALTER TABLE api_rotas ADD COLUMN host_livre INTEGER NOT NULL DEFAULT 1")
        if "opcoes" not in cols_a:  # opções por tipo de equipamento (Aruba: rodar no Conductor ou no MD do cliente)
            c.execute("ALTER TABLE api_rotas ADD COLUMN opcoes TEXT NOT NULL DEFAULT '{}'")
        c.execute("""CREATE TABLE IF NOT EXISTS f5_devices(
          id INTEGER PRIMARY KEY, nome TEXT NOT NULL, host TEXT NOT NULL, site TEXT DEFAULT '', obs TEXT DEFAULT '', criado TEXT)""")
        c.execute("""CREATE TABLE IF NOT EXISTS f5_mudancas(
          id INTEGER PRIMARY KEY, device_id INTEGER, nome TEXT, itens TEXT NOT NULL DEFAULT '[]', status TEXT NOT NULL DEFAULT 'rascunho',
          criado TEXT, criado_por TEXT, aplicado TEXT, aplicado_por TEXT, resultado TEXT)""")
        if "sincronizado" not in [r[1] for r in c.execute("PRAGMA table_info(f5_mudancas)")]:  # quando o sync levou a mudança ao par
            c.execute("ALTER TABLE f5_mudancas ADD COLUMN sincronizado TEXT")
            c.execute("ALTER TABLE f5_mudancas ADD COLUMN sincronizado_por TEXT")
        c.execute("""CREATE TABLE IF NOT EXISTS api_tokens(
          id INTEGER PRIMARY KEY, nome TEXT NOT NULL, token_hash TEXT NOT NULL UNIQUE, prefixo TEXT, criado TEXT, criado_por TEXT,
          ultimo_uso TEXT, ultimo_ip TEXT, usos INTEGER DEFAULT 0, ativo INTEGER NOT NULL DEFAULT 1)""")
        if "logs" not in [r[1] for r in c.execute("PRAGMA table_info(api_tokens)")]:  # token autorizado a ler a Logs API
            c.execute("ALTER TABLE api_tokens ADD COLUMN logs INTEGER NOT NULL DEFAULT 0")
        if "syslog" not in [r[1] for r in c.execute("PRAGMA table_info(api_tokens)")]:  # token autorizado a ler a API de syslog
            c.execute("ALTER TABLE api_tokens ADD COLUMN syslog INTEGER NOT NULL DEFAULT 0")
        cols_s = [r[1] for r in c.execute("PRAGMA table_info(sessoes)")]
        if cols_s and "origem" not in cols_s:
            c.execute("DROP TABLE sessoes")  # sessões antigas: todo mundo entra de novo
        c.execute("""CREATE TABLE IF NOT EXISTS sessoes(
          token_hash TEXT PRIMARY KEY, usuario_id INTEGER REFERENCES usuarios(id) ON DELETE CASCADE,
          usuario TEXT NOT NULL, perfil TEXT NOT NULL, origem TEXT NOT NULL DEFAULT 'local',
          criada REAL NOT NULL, expira REAL NOT NULL)""")
        cols_s = [r[1] for r in c.execute("PRAGMA table_info(sessoes)")]
        for col, tipo in (("ultimo", "REAL"), ("ip", "TEXT"), ("agente", "TEXT")):
            if col not in cols_s:
                c.execute(f"ALTER TABLE sessoes ADD COLUMN {col} {tipo}")
        c.execute("CREATE TABLE IF NOT EXISTS config(chave TEXT PRIMARY KEY, valor TEXT)")
        c.execute("""CREATE TABLE IF NOT EXISTS auditoria(
          id INTEGER PRIMARY KEY, quando TEXT NOT NULL, usuario TEXT, origem TEXT, ip TEXT, categoria TEXT NOT NULL,
          acao TEXT NOT NULL, alvo TEXT, detalhe TEXT, resultado TEXT NOT NULL DEFAULT 'ok')""")
        cols_u = [r[1] for r in c.execute("PRAGMA table_info(usuarios)")]
        if "origem" not in cols_u:
            c.execute("ALTER TABLE usuarios ADD COLUMN origem TEXT NOT NULL DEFAULT 'local'")
        cols_h = [r[1] for r in c.execute("PRAGMA table_info(historico)")]
        if "rede_usuario" not in cols_h:
            c.execute("ALTER TABLE historico ADD COLUMN rede_usuario TEXT")
        c.execute("DELETE FROM usuarios WHERE origem='tacacs'")  # quem é do ISE não tem conta no Phantom
        tem_mfa = c.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='mfa'").fetchone()
        c.execute("""CREATE TABLE IF NOT EXISTS mfa(
          usuario TEXT PRIMARY KEY, segredo TEXT NOT NULL, criado TEXT NOT NULL, ultimo_uso TEXT, ultimo_passo INTEGER DEFAULT 0,
          recuperacao TEXT NOT NULL DEFAULT '[]')""")
        c.execute("UPDATE mfa SET recuperacao='[]' WHERE recuperacao<>'[]'")  # códigos de recuperação suspensos (2026-12-17): zera os antigos
        if not tem_mfa:  # MFA passou a ser obrigatório: quem do TACACS já estava logado entra de novo
            c.execute("DELETE FROM sessoes WHERE origem='tacacs'")
        _migr_tech(c)
        c.execute(f"DELETE FROM config WHERE chave NOT IN ({','.join('?' * len(CFG_PADRAO))})", list(CFG_PADRAO))
        c.execute("DELETE FROM sessoes WHERE expira < ?", (time.time(),))
        # fabricantes removidos em 2026-12-13 (só Cisco e Juniper): o que sobrar vira Cisco
        c.execute("UPDATE circuitos SET fabricante='cisco_ios' WHERE fabricante NOT IN ('cisco_ios','juniper')")
        c.execute("UPDATE OR IGNORE catalogo SET fabricante='cisco_ios' WHERE fabricante NOT IN ('cisco_ios','juniper')")
        c.execute("DELETE FROM catalogo WHERE fabricante NOT IN ('cisco_ios','juniper')")
        # comando personalizado igual a um bloco padrão não precisa ficar no catálogo (2026-12-18)
        for _k, _f in FABRICANTES.items():
            for _p in _f["padrao"]:
                c.execute("DELETE FROM catalogo WHERE fabricante=? AND lower(trim(cmd))=lower(?)", (_k, _p.strip()))


try:
    FUSO = ZoneInfo(os.environ.get("TZ") or "America/Sao_Paulo")
except Exception:
    FUSO = ZoneInfo("America/Sao_Paulo")


def agora():
    return datetime.now(FUSO).strftime("%Y-%m-%d %H:%M:%S")


def agora_sp():  # hora de São Paulo sem fuso anexado, independente do fuso do servidor
    return datetime.now(FUSO).replace(tzinfo=None)


# ---------------------------------------------------------------- usuários e senhas
ITER = 240_000


def hash_senha(senha: str) -> str:
    sal = secrets.token_bytes(16)
    h = hashlib.pbkdf2_hmac("sha256", senha.encode(), sal, ITER)
    return f"pbkdf2_sha256${ITER}${sal.hex()}${h.hex()}"


def confere_senha(senha: str, guardado: str) -> bool:
    try:
        _, it, sal, h = guardado.split("$")
        calc = hashlib.pbkdf2_hmac("sha256", (senha or "").encode(), bytes.fromhex(sal), int(it))
        return hmac.compare_digest(calc.hex(), h)
    except Exception:
        return False


POLITICAS = {  # chave -> (padrão, mínimo, máximo, rótulo)
    "sessao_inatividade": (30, 0, 1440, "inatividade (min)"),
    "sessao_horas": (12, 1, 72, "duração máxima da sessão (h)"),
    "login_tentativas": (5, 3, 20, "tentativas de login"),
    "login_bloqueio_min": (5, 1, 120, "bloqueio após errar (min)"),
    "senha_minimo": (8, 8, 64, "tamanho mínimo da senha"),
}
_pol_cache = {"t": 0.0, "v": {}}


def politica(chave):
    if time.time() - _pol_cache["t"] > 5:
        try:
            c = cfg()
        except Exception:
            c = {}
        v = {}
        for k, (pad, mn, mx, _) in POLITICAS.items():
            try:
                x = int(c.get(k, pad))
            except (TypeError, ValueError):
                x = pad
            v[k] = x if (x == 0 and k == "sessao_inatividade") or mn <= x <= mx else pad
        _pol_cache.update(t=time.time(), v=v)
    return _pol_cache["v"][chave]


def senha_fraca(senha: str):
    minimo = politica("senha_minimo")
    if len(senha or "") < minimo:
        return f"A senha precisa ter pelo menos {minimo} caracteres."
    return None


_falhas = {}  # chave -> (n, bloqueado_ate)


def bloqueado(chave):
    n, ate = _falhas.get(chave, (0, 0))
    return time.time() < ate


def registra_falha(chave):
    n, ate = _falhas.get(chave, (0, 0))
    n += 1
    _falhas[chave] = (0, time.time() + politica("login_bloqueio_min") * 60) if n >= politica("login_tentativas") else (n, ate)


def limpa_falha(chave):
    _falhas.pop(chave, None)


LOGIN_AVISO_APOS = 3  # o Envio de eventos só avisa a partir da 4ª senha errada seguida (ou quando o login é bloqueado)
_seguidas = {}  # usuário -> (erros seguidos, último erro)


def falha_seguida(chave):
    """Conta erros seguidos de login do mesmo usuário (zera depois de 1 hora sem erro ou num login certo)."""
    n, t = _seguidas.get(chave, (0, 0))
    n = (0 if time.time() - t > 3600 else n) + 1
    _seguidas[chave] = (n, time.time())
    return n


def tok_hash(tok):
    return hashlib.sha256(tok.encode()).hexdigest()


# ---------------------------------------------------------------- configuração e TACACS+
CFG_PADRAO = {
    "eqx_relatorios": "", "eqx_ativo": "1", "eqx_modo": "intervalo", "eqx_intervalo_h": "6", "eqx_dias": "1,2,3,4,5,6,7", "eqx_horas": "08:00",  # JSON: [{"id", "rotulo", "nome"}]; vazio = relatórios padrão (EQX_PADRAO)
    "aci_fabrics": "[]", "dom_ativo": "1", "dom_intervalo_h": "12", "dom_modo": "intervalo", "dom_dias": "1,2,3,4,5", "dom_horas": "08:00", "dom_alerta_dias": "20", "dom_lote": "80", "dom_pausa_s": "2",
    "dom_registrobr_url": "https://registro.br/v2/ajax/avail/raw", "dom_godaddy_url": "https://api.godaddy.com",
    "dom_namecheap_url": "https://api.namecheap.com/xml.response",
    "ferr_rdap_url": "https://rdap.org",
    "lg_ativo": "1", "lg_intervalo_min": "15", "lg_asns": "", "lg_url": "https://stat.ripe.net",
    "cloud_ativo": "1", "cloud_intervalo_min": "5", "cloud_aws": "1", "cloud_azure": "1", "cloud_akamai": "1",
    "cloud_akamai_urls": "https://www.akamaistatus.com",
    "cloud_aws_urls": "https://status.aws.amazon.com/rss/all.rss", "cloud_azure_urls": "https://azure.status.microsoft/en-us/status/feed/",
    "cloud_regioes": "", "cloud_servicos": "",
    "syslog_rx_ativo": "0", "syslog_rx_dias_bruto": "7", "syslog_rx_dias_eventos": "90", "syslog_rx_livre_gb": "10",
    "syslog_rx_ignorar_phantom": "1",
    "graylog_url": "", "graylog_streams": "", "graylog_tls": "1", "graylog_importar": "0", "graylog_filtro": "",
    "webhook_syslog_cursor": "",
    "links_monitor_min": "0", "links_monitor_seg": "", "links_monitor_paralelo": "4",
    "links_chamado_modelo": "",
    "tacacs_ativo": "0", "tacacs_servidores": "[]", "tacacs_timeout": "5", "tacacs_tipo": "ascii",
    # syslog
    "syslog_ativo": "0", "syslog_host": "", "syslog_porta": "514", "syslog_protocolo": "udp", "syslog_formato": "5424",
    "syslog_facility": "local4", "syslog_comutacao": "1", "syslog_sistema": "1", "syslog_tls_verificar": "1",
    # sftp do backup
    "sftp_ativo": "0", "sftp_host": "", "sftp_porta": "22", "sftp_usuario": "", "sftp_pasta": "phantom",
    "sftp_auth": "senha", "sftp_hostkey": "", "sftp_manter": "30", "sftp_ultimo": "{}",
    # controle de acesso por IP (whitelist)
    "acl_ativo": "0", "acl_redes": "[]",
    # Logs API (/api/x/logs): ligada, mas só tokens autorizados leem
    "logs_api_ativo": "1",
    # API de syslog (/api/x/syslog): ligada, mas só tokens autorizados leem
    "syslog_api_ativo": "1",
    # segurança: comandos bloqueados ("" = lista padrão) e inatividade das sessões (minutos, 0 = desligado)
    "cmd_bloqueios": "", "migr_tech": "", "sessao_inatividade": "30",
    # políticas de acesso (Administração › Sessões e políticas)
    "sessao_horas": os.environ.get("PHANTOM_SESSAO_HORAS", "12"), "login_tentativas": "5", "login_bloqueio_min": "5",
    "senha_minimo": "8",
}
PRIV_ADMIN, PRIV_OPERADOR = 15, 7


def cfg():
    with closing(conectar()) as c:
        d = dict(CFG_PADRAO)
        d.update({r["chave"]: r["valor"] for r in c.execute("SELECT * FROM config")})
    return d


def cfg_salvar(novos: dict):
    with _db_lock, closing(conectar()) as c, c:
        for k, v in novos.items():
            if k in CFG_PADRAO:
                c.execute("INSERT INTO config(chave, valor) VALUES(?,?) ON CONFLICT(chave) DO UPDATE SET valor=excluded.valor", (k, str(v)))


def tacacs_chave():
    return os.environ.get("PHANTOM_TACACS_CHAVE", "")


def tacacs_ligado(c=None):
    c = c or cfg()
    return c["tacacs_ativo"] == "1" and bool(json.loads(c["tacacs_servidores"])) and bool(tacacs_chave())


def _servidores(c):
    out = []
    for s in json.loads(c["tacacs_servidores"]):
        host, _, porta = str(s).strip().rpartition(":") if str(s).count(":") == 1 else (str(s).strip(), "", "49")
        out.append((host or str(s).strip(), int(porta or 49)))
    return out


def tacacs_autenticar(usuario, senha, rem_addr="phantom", c=None, autorizar=False):
    """Tenta os servidores em ordem. Retorna dict(ok, erro, servidor, priv, atributos).
    'ok' None = nenhum servidor respondeu."""
    from tacacs_plus.client import TACACSClient
    from tacacs_plus.flags import TAC_PLUS_AUTHEN_TYPE_ASCII, TAC_PLUS_AUTHEN_TYPE_PAP
    c = c or cfg()
    tipo = TAC_PLUS_AUTHEN_TYPE_PAP if c["tacacs_tipo"] == "pap" else TAC_PLUS_AUTHEN_TYPE_ASCII
    falhas = []
    for host, porta in _servidores(c):
        try:
            cli = TACACSClient(host, porta, tacacs_chave(), timeout=int(c["tacacs_timeout"]))
            r = cli.authenticate(usuario, senha, authen_type=tipo, rem_addr=rem_addr, port="phantom")
            if not r.valid:
                return {"ok": False, "erro": "Usuário ou senha de rede incorretos.", "servidor": f"{host}:{porta}"}
            res = {"ok": True, "servidor": f"{host}:{porta}", "priv": None, "atributos": {}}
            if autorizar:
                try:
                    a = cli.authorize(usuario, arguments=[b"service=shell", b"cmd="], authen_type=tipo, rem_addr=rem_addr, port="phantom")
                    if a.valid:
                        args = {}
                        for x in (a.arguments or []):
                            x = x.decode(errors="ignore") if isinstance(x, bytes) else str(x)
                            k, sep, v = x.partition("=")
                            if not sep:
                                k, sep, v = x.partition("*")
                            args[k.strip()] = v.strip()
                        res["atributos"] = args
                        if args.get("priv-lvl", "").isdigit():
                            res["priv"] = int(args["priv-lvl"])
                except Exception as ex:
                    res["aviso"] = f"autorização falhou: {type(ex).__name__}"
            return res
        except ValueError as ex:
            falhas.append(f"{host}:{porta} (resposta ilegível — a chave PHANTOM_TACACS_CHAVE confere com a do ISE?)"
                          if "key" in str(ex).lower() else f"{host}:{porta} ({str(ex)[:80]})")
        except (socket.timeout, TimeoutError):
            falhas.append(f"{host}:{porta} (sem resposta em {c['tacacs_timeout']}s)")
        except OSError as ex:
            falhas.append(f"{host}:{porta} ({type(ex).__name__}: {ex.strerror or ex})")
        except Exception as ex:  # resposta inválida, chave errada etc.
            falhas.append(f"{host}:{porta} ({type(ex).__name__}: {str(ex)[:80]})")
    return {"ok": None, "erro": "Nenhum servidor TACACS respondeu: " + "; ".join(falhas) if falhas else "Nenhum servidor TACACS configurado."}


def tacacs_accounting(usuario, argumentos, rem_addr="phantom"):
    """Registro de accounting no ISE (best effort, nunca derruba a comutação)."""
    c = cfg()
    if not tacacs_ligado(c):
        return
    from tacacs_plus.client import TACACSClient
    from tacacs_plus.flags import TAC_PLUS_ACCT_FLAG_STOP
    args = [f"{k}={v}".encode()[:250] for k, v in argumentos.items()]
    for host, porta in _servidores(c):
        try:
            TACACSClient(host, porta, tacacs_chave(), timeout=int(c["tacacs_timeout"])).account(
                usuario, TAC_PLUS_ACCT_FLAG_STOP, arguments=args, rem_addr=rem_addr, port="phantom")
            return
        except Exception:
            continue


def perfil_tacacs(res, c=None):
    """priv-lvl do ISE -> perfil. Sem priv-lvl = somente leitura."""
    priv = res.get("priv")
    if priv is None:
        return "leitura"
    if priv >= PRIV_ADMIN:
        return "admin"
    if priv >= PRIV_OPERADOR:
        return "operador"
    return "leitura"


def ip_cliente(req):
    return (req.client.host if req.client else "phantom")[:60]


# ---------------------------------------------------------------- auditoria (log do sistema) + syslog
FACILITIES = {f"local{i}": 16 + i for i in range(8)} | {"user": 1, "auth": 4, "daemon": 3}
SEV = {"erro": 3, "aviso": 4, "nota": 5, "info": 6}
_fila_syslog = queue.Queue(maxsize=10000)
_syslog_estado = {"enviadas": 0, "descartadas": 0, "ultimo_erro": "", "ultimo_erro_em": "", "ultimo_envio": ""}


def _sd(v):
    return str(v).replace("\\", "\\\\").replace('"', '\\"').replace("]", "\\]")


def _kv(campos):
    out = []
    for k, v in campos.items():
        if v is None or v == "":
            continue
        v = str(v).replace("\n", " ").replace("\\", "\\\\").replace('"', '\\"')
        out.append(f'{k}="{v}"' if (" " in v or "=" in v or '"' in v) else f"{k}={v}")
    return " ".join(out)


def montar_syslog(c, tipo, sev, texto, campos):
    fac = FACILITIES.get(c["syslog_facility"], 20)
    pri = fac * 8 + SEV.get(sev, 6)
    host = (os.environ.get("PHANTOM_SYSLOG_HOSTNAME") or "phantom").replace(" ", "-")[:255]
    campos = {"tipo": tipo, **campos}
    if c["syslog_formato"] == "3164":
        d = datetime.now(FUSO)
        ts = f"{('Jan','Feb','Mar','Apr','May','Jun','Jul','Aug','Sep','Oct','Nov','Dec')[d.month - 1]} {d.day:>2} {d:%H:%M:%S}"
        return f"<{pri}>{ts} {host} phantom: {texto} | {_kv(campos)}"
    ts = datetime.now(FUSO).isoformat(timespec="milliseconds")
    sd = "[phantom@32473 " + " ".join(f'{k}="{_sd(v)}"' for k, v in campos.items() if v not in (None, "")) + "]"
    return f"<{pri}>1 {ts} {host} phantom - {tipo.upper()} {sd} {texto} | {_kv(campos)}"


def syslog_enfileirar(tipo, sev, texto, campos):
    """tipo: 'comutacao' ou 'sistema'. Nunca bloqueia nem derruba a requisição."""
    try:
        c = cfg()
        if c["syslog_ativo"] != "1" or not c["syslog_host"]:
            return
        if (tipo == "comutacao" and c["syslog_comutacao"] != "1") or (tipo == "sistema" and c["syslog_sistema"] != "1"):
            return
        _fila_syslog.put_nowait(montar_syslog(c, tipo, sev, texto, campos))
    except queue.Full:
        _syslog_estado["descartadas"] += 1
    except Exception as ex:
        _syslog_estado.update(ultimo_erro=f"montagem: {ex}", ultimo_erro_em=agora())


def _abrir_syslog(c):
    host, porta, proto = c["syslog_host"], int(c["syslog_porta"]), c["syslog_protocolo"]
    if proto == "udp":
        return ("udp", socket.socket(socket.AF_INET6 if ":" in host else socket.AF_INET, socket.SOCK_DGRAM), (host, porta))
    s = socket.create_connection((host, porta), timeout=8)
    if proto == "tls":
        ctx = ssl.create_default_context()
        if c["syslog_tls_verificar"] != "1":
            ctx.check_hostname = False
            ctx.verify_mode = ssl.CERT_NONE
        s = ctx.wrap_socket(s, server_hostname=host)
    s.settimeout(8)
    return (proto, s, None)


def syslog_enviar_agora(msg, c=None):
    """Envio síncrono (teste). Levanta exceção se falhar."""
    c = c or cfg()
    proto, s, dest = _abrir_syslog(c)
    try:
        dados = msg.encode("utf-8")
        if proto == "udp":
            s.sendto(dados[:8192], dest)
        else:
            s.sendall(f"{len(dados)} ".encode() + dados)  # RFC 6587 octet counting
    finally:
        s.close()


def trabalhador_syslog():
    conexao, chave = None, None
    while True:
        batida("syslog")
        try:
            msg = _fila_syslog.get(timeout=30)
        except queue.Empty:
            continue
        for tentativa in range(3):
            try:
                c = cfg()
                k = (c["syslog_host"], c["syslog_porta"], c["syslog_protocolo"], c["syslog_tls_verificar"])
                if conexao is None or k != chave:
                    if conexao:
                        try:
                            conexao[1].close()
                        except Exception:
                            pass
                    conexao, chave = _abrir_syslog(c), k
                proto, s, dest = conexao
                dados = msg.encode("utf-8")
                if proto == "udp":
                    s.sendto(dados[:8192], dest)
                else:
                    s.sendall(f"{len(dados)} ".encode() + dados)
                _syslog_estado["enviadas"] += 1
                _syslog_estado["ultimo_envio"] = agora()
                break
            except Exception as ex:
                _syslog_estado.update(ultimo_erro=f"{type(ex).__name__}: {str(ex)[:150]}", ultimo_erro_em=agora())
                try:
                    if conexao:
                        conexao[1].close()
                except Exception:
                    pass
                conexao = None
                time.sleep(2 * (tentativa + 1))
        else:
            _syslog_estado["descartadas"] += 1


def auditar(req, categoria, acao, alvo="", detalhe=None, resultado="ok", usuario=None, origem=None, sev=None, avisar=True):
    """Registra no log do sistema e manda para o syslog. Nunca derruba a requisição."""
    try:
        u = getattr(req.state, "usuario", None) if req is not None else None
        usuario = usuario or (u["usuario"] if u else "sistema")
        origem = origem or (u.get("origem", "local") if u else "")
        ip = ip_cliente(req) if req is not None else ""
        det = json.dumps(detalhe, ensure_ascii=False) if detalhe not in (None, "", {}) else ""
        with _db_lock, closing(conectar()) as c, c:
            c.execute("INSERT INTO auditoria(quando, usuario, origem, ip, categoria, acao, alvo, detalhe, resultado) VALUES(?,?,?,?,?,?,?,?,?)",
                      (agora(), usuario, origem, ip, categoria, acao, alvo, det[:20000], resultado))
        sev = sev or ("aviso" if resultado != "ok" else "info")
        if resultado != "ok" and categoria == "acesso" and avisar:
            webhook_enfileirar("login", "Segurança: " + acao[0].upper() + acao[1:], f"{acao[0].upper() + acao[1:]}: {alvo or usuario}.", "aviso",
                               {"Usuário": alvo or usuario, "IP de origem": ip, "Origem": origem, **({"Detalhe": det[:300]} if det else {})})
        elif resultado != "ok" and (categoria == "backup" or (categoria == "integracoes" and "backup" in acao)):
            webhook_enfileirar("backup", "Backup com falha", f"{acao[0].upper() + acao[1:]}{': ' + alvo if alvo else ''}.", "erro",
                               {"Item": alvo, **({"Detalhe": det[:300]} if det else {})})
        syslog_enfileirar("sistema", sev, f"{usuario} {acao} {alvo}".strip(),
                          {"usuario": usuario, "origem": origem, "ip": ip, "categoria": categoria, "acao": acao, "alvo": alvo,
                           "resultado": resultado, "detalhe": det[:900]})
    except Exception as ex:
        print("auditoria falhou:", ex, flush=True)


def diferencas(antes: dict, depois: dict, ignorar=("alterado", "criado")):
    out = {}
    for k, v in depois.items():
        if k in ignorar:
            continue
        a = antes.get(k)
        if str(a) != str(v):
            out[k] = [a, v]
    return out


# ---------------------------------------------------------------- SFTP (cópia do backup)
SFTP_CHAVE_ARQ = os.environ.get("PHANTOM_SFTP_CHAVE_ARQUIVO", "/run/phantom-sftp/chave")


def _fingerprint(chave):
    return f"{chave.get_name()} SHA256:" + base64.b64encode(hashlib.sha256(chave.asbytes()).digest()).decode().rstrip("=")


def sftp_conectar(c, aceitar_qualquer=False):
    """Abre (transport, sftp, fingerprint). Recusa se a chave do servidor não for a confiada."""
    import paramiko
    t = paramiko.Transport((c["sftp_host"], int(c["sftp_porta"] or 22)))
    t.banner_timeout = t.auth_timeout = 15
    try:
        t.start_client(timeout=15)
        fp = _fingerprint(t.get_remote_server_key())
        if not aceitar_qualquer:
            if not c["sftp_hostkey"]:
                raise PermissionError("A chave do servidor ainda não foi confirmada (use Testar conexão e Confiar).")
            if c["sftp_hostkey"] != fp:
                raise PermissionError(f"A chave do servidor MUDOU (esperada {c['sftp_hostkey']}, recebida {fp}). Envio bloqueado.")
        if c["sftp_auth"] == "chave":
            if not os.path.isfile(SFTP_CHAVE_ARQ):
                raise FileNotFoundError("Arquivo da chave privada não encontrado (pasta sftp\\chave da stack).")
            pk = paramiko.PKey.from_path(SFTP_CHAVE_ARQ, (os.environ.get("PHANTOM_SFTP_CHAVE_SENHA") or "").encode() or None)
            t.auth_publickey(c["sftp_usuario"], pk)
        else:
            senha = os.environ.get("PHANTOM_SFTP_SENHA", "")
            if not senha:
                raise ValueError("PHANTOM_SFTP_SENHA não está no .env.")
            t.auth_password(c["sftp_usuario"], senha)
        return t, paramiko.SFTPClient.from_transport(t), fp
    except Exception:
        t.close()
        raise


def _sftp_pasta(sftp, pasta):
    pasta = (pasta or ".").strip() or "."
    atual = ""
    for parte in [p for p in pasta.replace("\\", "/").split("/") if p] if pasta != "." else []:
        atual = f"{atual}/{parte}" if atual or pasta.startswith("/") else parte
        try:
            sftp.stat(atual)
        except IOError:
            sftp.mkdir(atual)
    return atual or "."


def _sftp_status(ok, msg, arquivo=""):
    cfg_salvar({"sftp_ultimo": json.dumps({"quando": agora(), "ok": ok, "msg": msg[:300], "arquivo": arquivo}, ensure_ascii=False)})


def sftp_testar(c):
    t = sftp = None
    try:
        t, sftp, fp = sftp_conectar(c, aceitar_qualquer=True)
        confiada = c["sftp_hostkey"] == fp
        if not confiada and c["sftp_hostkey"]:
            return {"ok": False, "fingerprint": fp, "erro": f"A chave do servidor é diferente da confiada ({c['sftp_hostkey']})."}
        pasta = _sftp_pasta(sftp, c["sftp_pasta"])
        teste = f"{pasta}/.phantom-teste-{secrets.token_hex(3)}"
        with sftp.open(teste, "w") as f:
            f.write("phantom")
        sftp.remove(teste)
        return {"ok": True, "fingerprint": fp, "confiada": confiada, "pasta": pasta}
    except Exception as ex:
        return {"ok": False, "erro": f"{type(ex).__name__}: {str(ex)[:200]}"}
    finally:
        if t:
            t.close()


def sftp_enviar(nome, req=None, usuario=None):
    """Envia um backup guardado. Retorna (ok, mensagem)."""
    c = cfg()
    if c["sftp_ativo"] != "1" or not c["sftp_host"]:
        return False, "SFTP desligado."
    t = None
    try:
        t, sftp, _ = sftp_conectar(c)
        pasta = _sftp_pasta(sftp, c["sftp_pasta"])
        destino = f"{pasta}/phantom-{nome}"
        tmp = destino + ".parcial"
        sftp.put(str(BACKUP_DIR / nome), tmp)
        try:
            sftp.remove(destino)
        except IOError:
            pass
        sftp.rename(tmp, destino)
        manter = int(c["sftp_manter"] or 0)
        if manter > 0:
            autos = sorted(f for f in sftp.listdir(pasta) if f.startswith("phantom-auto-") and f.endswith(".json"))
            for velho in autos[:-manter]:
                sftp.remove(f"{pasta}/{velho}")
        _sftp_status(True, f"enviado para {c['sftp_host']}:{destino}", nome)
        auditar(req, "integracoes", "enviou backup ao SFTP", nome, {"destino": f"{c['sftp_host']}:{destino}"}, usuario=usuario)
        return True, destino
    except Exception as ex:
        msg = f"{type(ex).__name__}: {str(ex)[:200]}"
        _sftp_status(False, msg, nome)
        auditar(req, "integracoes", "falhou ao enviar backup ao SFTP", nome, {"erro": msg}, resultado="falhou", usuario=usuario, sev="erro")
        return False, msg
    finally:
        if t:
            t.close()


def usuario_da_sessao(tok):
    if not tok:
        return None
    with closing(conectar()) as c:
        th = tok_hash(tok)
        s = c.execute("SELECT * FROM sessoes WHERE token_hash=? AND expira>?", (th, time.time())).fetchone()
        if not s:
            return None
        agora_s, ultimo = time.time(), s["ultimo"] or s["criada"]
        inat = politica("sessao_inatividade")
        if inat and agora_s - ultimo > inat * 60:
            with _db_lock:
                c.execute("DELETE FROM sessoes WHERE token_hash=?", (th,)); c.commit()
            return None
        if agora_s - ultimo > 30:
            with _db_lock:
                c.execute("UPDATE sessoes SET ultimo=? WHERE token_hash=?", (agora_s, th)); c.commit()
        if s["origem"] == "local":
            r = c.execute("SELECT * FROM usuarios WHERE id=? AND ativo=1", (s["usuario_id"],)).fetchone()
            return dict(r) if r else None
    if not tacacs_ligado():  # TACACS desligado derruba as sessões de quem entrou por ele
        return None
    return {"id": None, "usuario": s["usuario"], "nome": "", "perfil": s["perfil"], "ativo": 1, "origem": "tacacs",
            "senha_hash": "", "criado": None, "ultimo_login": None}


def pub_usuario(u):
    return {k: u[k] for k in ("id", "usuario", "nome", "perfil", "ativo", "criado", "ultimo_login", "origem")}


async def checar_senha(req: Request, senha: str):
    """Reconfirma a senha do usuário logado (local: hash; TACACS: pergunta ao ISE). None se ok."""
    u = req.state.usuario
    chave = "reauth:" + u["usuario"].lower()
    if bloqueado(chave):
        return "Muitas tentativas erradas. Aguarde alguns minutos."
    if u.get("origem") == "tacacs":
        r = await run_in_threadpool(tacacs_autenticar, u["usuario"], senha or "", ip_cliente(req))
        if r["ok"] is None:
            return r["erro"]
        ok = r["ok"]
    else:
        ok = confere_senha(senha, u["senha_hash"])
    if ok:
        limpa_falha(chave)
        return None
    registra_falha(chave)
    return "Senha incorreta."


def pode(req: Request, perfil_min: str):
    ordem = {"leitura": 0, "operador": 1, "admin": 2}
    u = getattr(req.state, "usuario", None)
    return bool(u) and ordem.get(u["perfil"], -1) >= ordem[perfil_min]


ABERTAS = ("/", "/health", "/manifest.webmanifest", "/apple-touch-icon.png", "/api/sessao", "/api/login", "/api/login/mfa", "/api/setup")


class Autenticacao(BaseHTTPMiddleware):
    async def dispatch(self, req, call_next):
        return com_cabecalhos(await self._dispatch(req, call_next))

    async def _dispatch(self, req, call_next):
        p = req.url.path
        req.state.usuario = None
        ip = ip_cliente(req)
        if not acl_permite(ip):
            acl_registrar_negado(req, ip)
            if p.startswith("/api/"):
                return JSONResponse({"ok": False, "erro": f"Acesso não permitido a partir de {ip}."}, status_code=403)
            return Response(PAGINA_NEGADA.replace("{ip}", ip.replace("<", "").replace(">", "")), status_code=403,
                            media_type="text/html; charset=utf-8", headers={"Cache-Control": "no-store"})
        if p.startswith("/api/x/") or p == "/api/x":  # Central de APIs: autentica por token (ou sessão) na própria rota
            _ctx_usuario.set("API (token)")
            return await call_next(req)
        if p in ABERTAS or p.startswith("/static/"):
            req.state.usuario = usuario_da_sessao(req.cookies.get(COOKIE))
            return await call_next(req)
        u = usuario_da_sessao(req.cookies.get(COOKIE))
        if not u:
            return JSONResponse({"ok": False, "erro": "Sessão expirada. Entre de novo.", "login": True}, status_code=401,
                                headers={"Cache-Control": "no-store"})
        req.state.usuario = u
        _ctx_usuario.set(u["usuario"])
        if req.method != "GET":  # proteção simples contra requisição de outro site
            origem = req.headers.get("origin")
            if origem and origem.split("://", 1)[-1] != req.headers.get("host"):
                return JSONResponse({"ok": False, "erro": "Origem não permitida."}, status_code=403)
        return await call_next(req)


def j(data, status=200):
    return JSONResponse(data, status_code=status, headers={"Cache-Control": "no-store"})


def erro(msg, status=400):
    return j({"ok": False, "erro": msg}, status)


async def corpo(req: Request):
    try:
        return await req.json()
    except Exception:
        return {}


async def exigir_senha(req: Request, dados: dict):
    if not pode(req, "operador"):
        return "Seu perfil é só de leitura."
    return await checar_senha(req, dados.get("senha") or req.headers.get("x-phantom-senha", ""))


async def credencial_rede(req: Request, d: dict):
    """Para comutar/testar. Retorna (erro, (usuario_ssh, senha_ssh) ou None, rede_usuario, nota)."""
    if not pode(req, "operador"):
        return "Seu perfil é só de leitura.", None, None, ""
    c = cfg()
    u = req.state.usuario
    ru = (d.get("rede_usuario") or "").strip()
    rs = d.get("rede_senha") or ""
    if not ru or not rs:
        return "Informe o seu usuário e senha de rede.", None, None, ""
    if u.get("origem") == "tacacs" and ru.lower() != u["usuario"].lower():
        return "Use o seu próprio usuário de rede (o mesmo do login no Phantom).", None, None, ""
    chave = "rede:" + u["usuario"].lower()
    if bloqueado(chave):
        return "Muitas tentativas erradas. Aguarde alguns minutos.", None, None, ""
    if not tacacs_ligado(c):  # sem TACACS no Phantom: quem valida é o próprio equipamento (modo real)
        nota = "credencial de rede validada pelo próprio equipamento"
        return None, (ru, rs), ru, nota
    r = await run_in_threadpool(tacacs_autenticar, ru, rs, ip_cliente(req), c)
    if r["ok"] is None:
        return r["erro"], None, None, ""
    if not r["ok"]:
        registra_falha(chave)
        return "Usuário ou senha de rede incorretos (TACACS).", None, None, ""
    limpa_falha(chave)
    return None, (ru, rs), ru, f"credencial de rede validada no TACACS ({r['servidor']})"


def exigir_operador(req: Request):
    return None if pode(req, "operador") else "Seu perfil é só de leitura."


# ---------------------------------------------------------------- serialização
def circ_dict(r):
    d = dict(r)
    d["cmds_desligar"] = json.loads(d["cmds_desligar"] or "[]")
    d["cmds_religar"] = json.loads(d["cmds_religar"] or "[]")
    for k in ("teste_contem", "teste_nao_contem"):
        try:
            d[k] = json.loads(d.get(k) or "[]")
        except ValueError:
            d[k] = []
    d["ligado"] = bool(d["ligado"])
    d["fabricante_label"] = FABRICANTES.get(d["fabricante"], {}).get("label", d["fabricante"])
    return d


def montar(cmds, c):
    out = []
    for cmd in cmds:
        for v in VARIAVEIS:
            cmd = cmd.replace("{" + v + "}", str(c.get(v) or ""))
        out.append(cmd)
    return out


# ---------------------------------------------------------------- SSH
def credenciais(fab):
    k = fab.upper()
    u = os.environ.get(f"SSH_USUARIO_{k}") or os.environ.get("SSH_USUARIO", "")
    p = os.environ.get(f"SSH_SENHA_{k}") or os.environ.get("SSH_SENHA", "")
    e = os.environ.get(f"SSH_ENABLE_{k}") or os.environ.get("SSH_ENABLE", "")
    return u, p, e


def ssh_executar(c, cmds, so_testar=False, cred=None):
    """Executa a sequência linha a linha, como digitada. Retorna (ok, transcrição).
    cred=(usuario, senha) do analista; sem cred usa a conta de serviço do .env."""
    from netmiko import ConnectHandler  # import tardio: só no modo real
    fab = FABRICANTES[c["fabricante"]]
    u, p, e = credenciais(c["fabricante"])
    if cred:
        u, p = cred
    if not u or not p:
        return False, "Credenciais SSH ausentes: defina SSH_USUARIO e SSH_SENHA no .env (ou ligue a credencial do analista)."
    params = dict(device_type=fab["netmiko"], host=c["host"], port=int(c.get("porta") or 22), username=u, password=p,
                  timeout=15, auth_timeout=15, banner_timeout=15, conn_timeout=10, fast_cli=False)
    if e:
        params["secret"] = e
    linhas = [f"usuário SSH: {u}"]
    try:
        with ConnectHandler(**params) as conn:
            if e and fab["netmiko"].startswith("cisco"):
                conn.enable()
            prompt = conn.find_prompt()
            linhas.append(f"conectado: {prompt}")
            if so_testar:
                return True, "\n".join(linhas)
            for cmd in cmds:
                saida = conn.send_command_timing(cmd, strip_prompt=False, strip_command=False,
                                                 read_timeout=90, last_read=2.0)
                linhas.append(f"{prompt} {cmd}\n{saida}".rstrip())
                if ERROS_CLI.search(saida or ""):
                    linhas.append("!! erro detectado — sequência interrompida")
                    try:  # tenta sair do modo de configuração sem aplicar nada pendente
                        if c["fabricante"] == "juniper":
                            conn.send_command_timing("rollback 0", read_timeout=30)
                            conn.send_command_timing("exit configuration-mode", read_timeout=30)
                        else:
                            conn.send_command_timing("end", read_timeout=30)
                    except Exception:
                        pass
                    return False, "\n".join(linhas)
        return True, "\n".join(linhas)
    except Exception as ex:  # timeout, autenticação, rota…
        detalhe = " ".join(l.strip() for l in str(ex).splitlines() if l.strip())[:500]
        linhas.append(f"!! falha SSH: {type(ex).__name__}: {detalhe}")
        return False, "\n".join(linhas)


# ---------------------------------------------------------------- rotas
SAUDE_TRAB = {  # trabalhador -> (nome exibido, segundos sem batimento até considerar parado)
    "links-monitor": ("Monitoramento de links", 600), "webhook": ("Envio de eventos (despacho)", 120),
    "syslog-supervisor": ("Supervisor do coletor de syslog", 120), "syslog": ("Envio de logs por syslog", 180),
    "backup-diario": ("Backup diário e certificado", 1800), "dns-stats": ("Estatísticas de DNS", None),
    "cloud": ("Status das nuvens (AWS, Azure e Akamai)", 2400),
    "looking-glass": ("Looking Glass (RIPEstat)", 18000),
    "dominios": ("Domínios (Registro.br, GoDaddy e Namecheap)", 8 * 86400),
    "aci-inventario": ("ACI: coleta do inventário, mudanças e contadores das interfaces", 1800),
    "equinix": ("Equinix: relatórios de energia e temperatura", 8 * 3600),
}


def saude_trabalhadores():
    vivos = {t.name for t in threading.enumerate()}
    out = []
    for k, (nome, lim) in SAUDE_TRAB.items():
        b = _batidas.get(k, {"t": 0, "det": ""})
        if k == "dns-stats":
            lim = max(600, DNS_STATS_MIN * 60 * 3 + 300) if DNS_STATS_MIN > 0 else None
        if b.get("off"):
            est = "desligado"
        elif k not in vivos:
            est = "parado"
        elif lim and b["t"] and time.time() - b["t"] > lim:
            est = "atrasado"
        else:
            est = "normal"
        out.append({"id": k, "nome": nome, "estado": est, "ultimo_s": round(time.time() - b["t"]) if b["t"] else None, "detalhe": b.get("det", "")})
    return out


def _dir_tam(p):
    try:
        return sum(f.stat().st_size for f in Path(p).rglob("*") if f.is_file())
    except OSError:
        return 0


def saude_dados():
    trab = saude_trabalhadores()
    with closing(conectar()) as c:
        cont = {r[0]: r[1] for r in c.execute("SELECT status, COUNT(*) FROM webhook_saida GROUP BY status")}
        f24 = c.execute("SELECT COUNT(*) FROM webhook_saida WHERE status='falhou' AND criado_e > ?", (time.time() - 86400,)).fetchone()[0]
        mais_velho = c.execute("SELECT MIN(criado_e) FROM webhook_saida WHERE status='pendente'").fetchone()[0]
        try:
            sess = c.execute("SELECT COUNT(*) FROM sessoes").fetchone()[0]
        except sqlite3.Error:
            sess = None
    try:
        du = shutil.disk_usage(DATA)
        disco = {"total": du.total, "livre": du.free, "usado": du.used}
    except OSError:
        disco = {}
    db_tam = lambda p: sum((Path(str(p) + suf).stat().st_size if Path(str(p) + suf).exists() else 0) for suf in ("", "-wal", "-shm"))
    sp = _syslog_proc.get("p")
    mon = {"seg": links_monitor_seg(), "paralelo": links_monitor_paralelo(), **_links_mon}
    mon["lento"] = bool(mon["seg"] and mon.get("dur_s") and mon["dur_s"] > mon["seg"])
    return {
        "ok": all(t["estado"] in ("normal", "desligado") for t in trab) and not (cfg().get("syslog_rx_ativo") == "1" and not (sp is not None and sp.poll() is None)),
        "processo": {"pid": os.getpid(), "inicio": datetime.fromtimestamp(_INICIO, FUSO).strftime("%Y-%m-%d %H:%M:%S"), "uptime_s": round(time.time() - _INICIO),
                     "python": sys.version.split()[0], "threads": threading.active_count(), "sessoes": sess},
        "trabalhadores": trab,
        "filas": {"syslog": {"n": _fila_syslog.qsize(), "max": _fila_syslog.maxsize}, "webhook": {"n": _fila_webhook.qsize(), "max": _fila_webhook.maxsize}},
        "saida": {"pendente": cont.get("pendente", 0), "enviado": cont.get("enviado", 0), "falhou": cont.get("falhou", 0), "falhas_24h": f24,
                  "nao_enviado": cont.get("nao_enviado", 0), "fora": [w["nome"] for w in webhook_lista(True) if wh_dest_estado(w["id"])["estado"] == "fora"],
                  "mais_antigo_s": round(time.time() - mais_velho) if mais_velho else None,
                  "entregadores": sum(1 for t in _wh_entregadores.values() if t.is_alive())},
        "monitor": mon,
        "coletor": {"ligado": cfg().get("syslog_rx_ativo") == "1", "rodando": sp is not None and sp.poll() is None, "quedas": _syslog_proc.get("quedas", 0),
                    "erro": _syslog_proc.get("erro", ""), "porta": SYSLOG_PORTA},
        "disco": {**disco, "banco": db_tam(DB), "syslog": _dir_tam(SYSLOG_DIR), "backups": _dir_tam(BACKUP_DIR)},
    }


async def saude_api(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    return j(await run_in_threadpool(saude_dados))


async def health(_):
    trab = saude_trabalhadores()
    ruins = [t["id"] for t in trab if t["estado"] in ("parado", "atrasado")]
    sp = _syslog_proc.get("p")
    if cfg().get("syslog_rx_ativo") == "1" and not (sp is not None and sp.poll() is None) and time.time() - _INICIO > 60:
        ruins.append("coletor-syslog")
    return j({"ok": not ruins, **({"trabalhadores_com_problema": ruins} if ruins else {})}, 503 if ruins else 200)


async def index(_):
    return FileResponse(BASE / "index.html", headers={"Cache-Control": "no-store"})


async def manifest(_):
    return FileResponse(BASE / "static" / "manifest.webmanifest", media_type="application/manifest+json")


async def touch_icon(_):
    return FileResponse(BASE / "static" / "phantom-180.png", media_type="image/png")


async def estado(_):
    with closing(conectar()) as c:
        grupos = [dict(g) for g in c.execute("SELECT * FROM grupos ORDER BY ordem, id")]
        circs = [circ_dict(r) for r in c.execute("SELECT * FROM circuitos ORDER BY CASE papel WHEN 'ativo' THEN 0 ELSE 1 END, id")]
    for x in circs:
        x.pop("teste_saida", None)  # a saída completa vem só ao abrir o resultado
    for g in grupos:
        g["circuitos"] = [x for x in circs if x["grupo_id"] == g["id"]]
    resumo = {"total": len(circs),
              "ativos": sum(1 for x in circs if x["ligado"] and x["papel"] == "ativo"),
              "standby": sum(1 for x in circs if x["ligado"] and x["papel"] == "standby"),
              "desligados": sum(1 for x in circs if not x["ligado"])}
    c = cfg()
    return j({"ok": True, "modo": "real", "grupos": grupos, "resumo": resumo,
              "credencial_ssh": "usuario", "tacacs": tacacs_ligado(c)})


async def catalogo(_):
    with closing(conectar()) as c:
        extras = [dict(r) for r in c.execute("SELECT * FROM catalogo ORDER BY id")]
        ocultos = {(r["fabricante"], r["cmd"].lower()) for r in c.execute("SELECT * FROM catalogo_oculto")}
    out = {}
    for k, f in FABRICANTES.items():
        out[k] = {"label": f["label"], "exemplo_if": f["exemplo_if"],
                  "padrao": [p for p in f["padrao"] if (k, p.lower()) not in ocultos],
                  "desligar": f["desligar"], "religar": f["religar"],
                  "custom": [{"id": e["id"], "cmd": e["cmd"], "bloqueado": bool(comando_bloqueado(k, e["cmd"]))}
                             for e in extras if e["fabricante"] == k]}
    return j({"ok": True, "fabricantes": out, "variaveis": list(VARIAVEIS)})


async def catalogo_add(req):
    d = await corpo(req)
    if (m := exigir_operador(req)):
        return erro(m, 403)
    fab, cmd = d.get("fabricante"), (d.get("cmd") or "").strip()
    if fab not in FABRICANTES or not cmd or len(cmd) > 400:
        return erro("Comando ou fabricante inválido.")
    if (m := checar_comandos(fab, [cmd])):
        auditar(req, "seguranca", "tentou cadastrar comando bloqueado no catálogo", FABRICANTES[fab]["label"], {"cmd": cmd}, resultado="falhou")
        return erro(m)
    nat = next((x for x in FABRICANTES[fab]["padrao"] if x.strip().lower() == cmd.lower()), None)
    if nat:  # é um comando de fábrica: não duplica; se tinha sido removido, volta
        with _db_lock, closing(conectar()) as c, c:
            volta = c.execute("DELETE FROM catalogo_oculto WHERE fabricante=? AND lower(cmd)=lower(?)", (fab, nat)).rowcount
        if volta:
            auditar(req, "circuitos", "restaurou comando nativo", FABRICANTES[fab]["label"], {"cmd": nat})
        return j({"ok": True})
    with _db_lock, closing(conectar()) as c, c:
        novo = c.execute("INSERT OR IGNORE INTO catalogo(fabricante, cmd) VALUES(?,?)", (fab, cmd)).rowcount
    if novo:
        auditar(req, "circuitos", "adicionou comando ao catálogo", FABRICANTES[fab]["label"], {"cmd": cmd})
    return j({"ok": True})


async def catalogo_nativo_del(req):  # esconde um comando de fábrica do Phantom (volta se for adicionado de novo)
    d = await corpo(req)
    if (m := exigir_operador(req)):
        return erro(m, 403)
    fab, cmd = d.get("fabricante"), (d.get("cmd") or "").strip()
    nat = next((x for x in FABRICANTES.get(fab, {}).get("padrao", []) if x.lower() == cmd.lower()), None)
    if not nat:
        return erro("Comando nativo não encontrado.")
    with _db_lock, closing(conectar()) as c, c:
        c.execute("INSERT OR IGNORE INTO catalogo_oculto(fabricante, cmd) VALUES(?,?)", (fab, nat))
    auditar(req, "circuitos", "removeu comando nativo", FABRICANTES[fab]["label"], {"cmd": nat})
    return j({"ok": True})


async def catalogo_del(req):
    if (m := exigir_operador(req)):
        return erro(m, 403)
    with _db_lock, closing(conectar()) as c, c:
        r = c.execute("SELECT * FROM catalogo WHERE id=?", (req.path_params["id"],)).fetchone()
        c.execute("DELETE FROM catalogo WHERE id=?", (req.path_params["id"],))
    if r:
        auditar(req, "circuitos", "removeu comando do catálogo", FABRICANTES.get(r["fabricante"], {}).get("label", r["fabricante"]), {"cmd": r["cmd"]})
    return j({"ok": True})


async def auth_check(req):
    d = await corpo(req)
    m = await checar_senha(req, d.get("senha", ""))
    return erro(m, 401) if m else j({"ok": True})


def validar_grupo(d):
    nome = (d.get("nome") or "").strip()
    modo = d.get("modo") or "ativo-standby"
    if not nome or len(nome) > 120:
        return None, "Nome do grupo é obrigatório."
    if modo not in ("ativo-standby", "ativo-ativo"):
        return None, "Modo inválido."
    g = {"nome": nome, "site": (d.get("site") or "").strip()[:120], "modo": modo}
    if "localidade_id" in d:
        try:
            g["localidade_id"] = int(d["localidade_id"]) if d["localidade_id"] not in (None, "", 0, "0") else None
        except (TypeError, ValueError):
            return None, "Localidade inválida."
    return g, None


async def grupo_criar(req):
    d = await corpo(req)
    if (m := exigir_operador(req)):
        return erro(m, 403)
    g, m = validar_grupo(d)
    if m:
        return erro(m)
    with _db_lock, closing(conectar()) as c, c:
        cur = c.execute("INSERT INTO grupos(nome, site, modo, ordem) VALUES(?,?,?, (SELECT COALESCE(MAX(ordem),0)+1 FROM grupos))",
                        (g["nome"], g["site"], g["modo"]))
    auditar(req, "circuitos", "criou grupo", g["nome"], g)
    return j({"ok": True, "id": cur.lastrowid})


async def grupo_alterar(req):
    d = await corpo(req)
    if (m := exigir_operador(req)):
        return erro(m, 403)
    g, m = validar_grupo(d)
    if m:
        return erro(m)
    with _db_lock, closing(conectar()) as c, c:
        antes = c.execute("SELECT * FROM grupos WHERE id=?", (req.path_params["id"],)).fetchone()
        if g.get("localidade_id") and not c.execute("SELECT 1 FROM localidades WHERE id=?", (g["localidade_id"],)).fetchone():
            return erro("Localidade não encontrada.")
        c.execute("UPDATE grupos SET nome=?, site=?, modo=? WHERE id=?", (g["nome"], g["site"], g["modo"], req.path_params["id"]))
        if "localidade_id" in g:
            c.execute("UPDATE grupos SET localidade_id=? WHERE id=?", (g["localidade_id"], req.path_params["id"]))
    if antes and (dif := diferencas(dict(antes), g)):
        auditar(req, "circuitos", "editou grupo", g["nome"], dif)
    return j({"ok": True})


async def grupo_apagar(req):
    if (m := await exigir_senha(req, {})):
        return erro(m, 401)
    gid = req.path_params["id"]
    with _db_lock, closing(conectar()) as c, c:
        if c.execute("SELECT COUNT(*) FROM circuitos WHERE grupo_id=?", (gid,)).fetchone()[0]:
            return erro("O grupo ainda tem circuitos. Apague ou mova os circuitos primeiro.")
        g = c.execute("SELECT * FROM grupos WHERE id=?", (gid,)).fetchone()
        c.execute("DELETE FROM grupos WHERE id=?", (gid,))
    if g:
        auditar(req, "circuitos", "apagou grupo", g["nome"], dict(g), sev="nota")
    return j({"ok": True})


def validar_circuito(d):
    obrig = {"grupo_id": "grupo", "nome": "nome do link", "fabricante": "fabricante", "host": "equipamento (IP/hostname)",
             "interface": "interface"}
    for k, rot in obrig.items():
        if not str(d.get(k) or "").strip():
            return None, f"Preencha: {rot}."
    if d["fabricante"] not in FABRICANTES:
        return None, "Fabricante inválido."
    if d.get("papel", "ativo") not in ("ativo", "standby"):
        return None, "Papel inválido."
    host = str(d["host"]).strip()
    if not re.fullmatch(r"[A-Za-z0-9.\-:_]{1,253}", host):
        return None, "Equipamento deve ser um IP ou hostname."
    try:
        porta = int(d.get("porta") or 22)
        assert 1 <= porta <= 65535
    except Exception:
        return None, "Porta SSH inválida."
    def lista(x):
        x = x or []
        if not isinstance(x, list) or len(x) > 60 or any(not isinstance(i, str) or len(i) > 400 for i in x):
            raise ValueError
        return [i.strip() for i in x if i.strip()]
    try:
        off, on = lista(d.get("cmds_desligar")), lista(d.get("cmds_religar"))
    except ValueError:
        return None, "Sequência de comandos inválida."
    if (m := checar_comandos(d["fabricante"], off + on)):
        return None, m
    s = lambda k, n=120: str(d.get(k) or "").strip()[:n]
    t, m = validar_teste(d)
    if m:
        return None, m
    return {**t, "grupo_id": int(d["grupo_id"]), "nome": s("nome"), "tipo": s("tipo", 30), "site": s("site", 40), "operadora": s("operadora"), "designacao": s("designacao"),
            "velocidade": s("velocidade", 40), "fabricante": d["fabricante"], "host": host, "porta": porta,
            "equipamento": s("equipamento"), "interface": s("interface", 80), "papel": d.get("papel", "ativo"),
            "cmds_desligar": json.dumps(off), "cmds_religar": json.dumps(on)}, None


async def circuito_ler(req):
    with closing(conectar()) as c:
        r = c.execute("SELECT * FROM circuitos WHERE id=?", (req.path_params["id"],)).fetchone()
    return j({"ok": True, "circuito": circ_dict(r)}) if r else erro("Circuito não encontrado.", 404)


async def circuito_criar(req):
    d = await corpo(req)
    if (m := exigir_operador(req)):
        return erro(m, 403)
    v, m = validar_circuito(d)
    if m:
        return erro(m)
    v["criado"] = v["alterado"] = agora()
    with _db_lock, closing(conectar()) as c, c:
        if not c.execute("SELECT 1 FROM grupos WHERE id=?", (v["grupo_id"],)).fetchone():
            return erro("Grupo não existe.")
        cols = ",".join(v)
        cur = c.execute(f"INSERT INTO circuitos({cols}) VALUES({','.join('?' * len(v))})", list(v.values()))
        if v.get("site"):
            c.execute("INSERT OR IGNORE INTO sites(nome) VALUES(?)", (v["site"],))
        if v.get("operadora"):
            c.execute("INSERT OR IGNORE INTO operadoras(nome) VALUES(?)", (v["operadora"],))
        if v.get("tipo"):
            c.execute("INSERT OR IGNORE INTO tipos(nome) VALUES(?)", (v["tipo"],))
        gn = c.execute("SELECT nome FROM grupos WHERE id=?", (v["grupo_id"],)).fetchone()[0]
    auditar(req, "circuitos", "criou circuito", f"{v['nome']} ({gn})",
            {k: v[k] for k in ("operadora", "designacao", "fabricante", "host", "equipamento", "interface", "papel")})
    return j({"ok": True, "id": cur.lastrowid})


async def circuito_alterar(req):
    d = await corpo(req)
    if (m := exigir_operador(req)):
        return erro(m, 403)
    v, m = validar_circuito(d)
    if m:
        return erro(m)
    v["alterado"] = agora()
    with _db_lock, closing(conectar()) as c, c:
        antes = c.execute("SELECT * FROM circuitos WHERE id=?", (req.path_params["id"],)).fetchone()
        sets = ",".join(f"{k}=?" for k in v)
        c.execute(f"UPDATE circuitos SET {sets} WHERE id=?", [*v.values(), req.path_params["id"]])
        if v.get("site"):
            c.execute("INSERT OR IGNORE INTO sites(nome) VALUES(?)", (v["site"],))
        if v.get("operadora"):
            c.execute("INSERT OR IGNORE INTO operadoras(nome) VALUES(?)", (v["operadora"],))
        if v.get("tipo"):
            c.execute("INSERT OR IGNORE INTO tipos(nome) VALUES(?)", (v["tipo"],))
        gn = c.execute("SELECT nome FROM grupos WHERE id=?", (v["grupo_id"],)).fetchone()
    if antes and (dif := diferencas(dict(antes), v)):
        auditar(req, "circuitos", "editou circuito", f"{v['nome']} ({gn[0] if gn else '?'})", dif)
    return j({"ok": True})


async def circuito_apagar(req):
    if (m := await exigir_senha(req, {})):
        return erro(m, 401)
    with _db_lock, closing(conectar()) as c, c:
        r = c.execute("SELECT c.*, g.nome AS grupo_nome FROM circuitos c JOIN grupos g ON g.id=c.grupo_id WHERE c.id=?",
                      (req.path_params["id"],)).fetchone()
        c.execute("DELETE FROM circuitos WHERE id=?", (req.path_params["id"],))
    if r:
        auditar(req, "circuitos", "apagou circuito", f"{r['nome']} ({r['grupo_nome']})",
                {k: r[k] for k in ("operadora", "designacao", "fabricante", "host", "equipamento", "interface", "papel")}, sev="nota")
    return j({"ok": True})


_comutando = threading.Lock()


async def comutar(req):
    d = await corpo(req)
    acao = d.get("acao")
    motivo = (d.get("motivo") or "").strip()[:300]
    if acao not in ("desligar", "religar"):
        return erro("Ação inválida.")
    if not motivo:
        return erro("Informe o motivo / chamado.")
    with closing(conectar()) as c:
        r = c.execute("SELECT c.*, g.nome AS grupo_nome FROM circuitos c JOIN grupos g ON g.id=c.grupo_id WHERE c.id=?",
                      (req.path_params["id"],)).fetchone()
    if not r:
        return erro("Circuito não encontrado.", 404)
    circ = circ_dict(r)
    if acao == "desligar" and not circ["ligado"]:
        return erro("O link já está desligado.")
    if acao == "religar" and circ["ligado"]:
        return erro("O link já está ligado.")
    cmds = montar(circ["cmds_desligar"] if acao == "desligar" else circ["cmds_religar"], circ)
    if not cmds:
        return erro(f"Este circuito não tem sequência para {acao}. Edite o circuito e monte os comandos.")
    if (m := checar_comandos(circ["fabricante"], cmds)):
        auditar(req, "seguranca", "comutação barrada: comando bloqueado", circ["nome"], {"acao": acao}, resultado="falhou", sev="aviso")
        return erro(m)
    m, cred, rede_u, nota = await credencial_rede(req, d)
    if m:
        return erro(m, 401)
    if not _comutando.acquire(blocking=False):
        return erro("Já existe uma comutação em andamento. Aguarde.", 409)
    try:
        cab = f"[{nota}]\n" if nota else ""
        ok, saida = await run_in_threadpool(ssh_executar, circ, cmds, False, cred)
        saida = cab + saida
        with _db_lock, closing(conectar()) as c, c:
            if ok:
                c.execute("UPDATE circuitos SET ligado=?, alterado=? WHERE id=?", (0 if acao == "desligar" else 1, agora(), circ["id"]))
            c.execute("INSERT INTO historico(quando, usuario, circuito_id, circuito, grupo, acao, motivo, resultado, simulado, saida, rede_usuario)"
                      " VALUES(?,?,?,?,?,?,?,?,?,?,?)",
                      (agora(), req.state.usuario["usuario"], circ["id"], circ["nome"], circ["grupo_nome"], acao, motivo,
                       "ok" if ok else "falhou", 0, saida[-20000:], rede_u))
    finally:
        _comutando.release()
    webhook_enfileirar("comutacao", "Comutação de circuito" + ("" if ok else " (falhou)"),
                       f"{req.state.usuario['usuario']} {'desligou' if acao == 'desligar' else 'religou'} o circuito {circ['nome']} ({circ['grupo_nome']}).",
                       "info" if ok else "erro",
                       {"Circuito": circ["nome"], "Grupo": circ["grupo_nome"], "Ação": acao, "Resultado": "ok" if ok else "falhou",
                        "Operadora": circ["operadora"] or "", "Equipamento": circ["equipamento"] or circ["host"], "Interface": circ["interface"] or "",
                        "Usuário": req.state.usuario["usuario"], "Motivo": motivo or ""})
    syslog_enfileirar("comutacao", "nota" if ok else "erro",
                      f"{req.state.usuario['usuario']} {'desligou' if acao == 'desligar' else 'religou'} {circ['nome']} ({circ['grupo_nome']})",
                      {"usuario": req.state.usuario["usuario"], "rede_usuario": rede_u, "ip": ip_cliente(req), "acao": acao,
                       "circuito": circ["nome"], "grupo": circ["grupo_nome"], "operadora": circ["operadora"], "designacao": circ["designacao"],
                       "equipamento": circ["equipamento"] or circ["host"], "interface": circ["interface"], "motivo": motivo,
                       "resultado": "ok" if ok else "falhou"})
    await run_in_threadpool(tacacs_accounting, rede_u or req.state.usuario["usuario"], {
        "service": "shell", "task_id": str(int(time.time())), "protocol": "phantom",
        "cmd": f"phantom {acao} {circ['nome']} ({circ['grupo_nome']}) {circ['equipamento'] or circ['host']} {circ['interface']}",
        "phantom-usuario": req.state.usuario["usuario"], "phantom-resultado": "ok" if ok else "falhou",
        "phantom-motivo": motivo[:120]}, ip_cliente(req))
    return j({"ok": ok, "saida": saida,
              **({} if ok else {"erro": "A execução falhou. O estado do link não foi alterado — veja a saída."})},
             200 if ok else 502)


async def testar(req):
    d = await corpo(req)
    m, cred, _, nota = await credencial_rede(req, d)
    if m:
        return erro(m, 401)
    with closing(conectar()) as c:
        r = c.execute("SELECT * FROM circuitos WHERE id=?", (req.path_params["id"],)).fetchone()
    if not r:
        return erro("Circuito não encontrado.", 404)
    ok, saida = await run_in_threadpool(ssh_executar, circ_dict(r), [], True, cred)
    auditar(req, "circuitos", "testou acesso SSH", f"{r['nome']} ({r['equipamento'] or r['host']})", {"rede_usuario": _},
            resultado="ok" if ok else "falhou")
    return j({"ok": ok, "saida": saida}, 200 if ok else 502)


# ---------------------------------------------------------------- teste do link (2026-12-18)
# O analista escolhe no cadastro: interface up, vizinho BGP estabelecido, personalizado (comando + deve conter /
# não deve conter) ou sem teste. Só comandos de leitura (show, ping). Roda quando alguém clica em Testar.
TESTE_TIPOS = ("", "interface", "bgp", "personalizado")
TESTE_PREFIXOS = ("show ", "ping ", "traceroute ")


def validar_teste(d):
    tipo = str(d.get("teste_tipo") or "").strip()
    if tipo not in TESTE_TIPOS:
        return None, "Tipo de teste inválido."
    viz = str(d.get("vizinho") or "").strip()[:80]
    if viz and not re.fullmatch(r"[0-9A-Fa-f:.%a-zA-Z_\-]{1,80}", viz):
        return None, "Vizinho BGP deve ser um IP (ex.: 200.1.1.2)."
    if tipo == "bgp" and not viz:
        return None, "Preencha o Vizinho BGP para o teste de BGP."
    def linhas(k, n=10, tam=200):
        x = d.get(k) or []
        if isinstance(x, str):
            x = x.splitlines()
        if not isinstance(x, list):
            raise ValueError
        return [str(i).strip()[:tam] for i in x if str(i).strip()][:n]
    try:
        cmds, contem, nao = linhas("teste_cmd", 5, 400), linhas("teste_contem"), linhas("teste_nao_contem")
    except ValueError:
        return None, "Campos do teste inválidos."
    if tipo == "personalizado" and not cmds:
        return None, "Escreva o comando do teste personalizado."
    for cmd in cmds:
        if not cmd.lower().startswith(TESTE_PREFIXOS) and cmd.lower() not in ("show",):
            return None, f'O teste só aceita comandos de leitura (show, ping, traceroute): "{cmd}".'
    if cmds and (m := checar_comandos(d.get("fabricante") or "cisco_ios", cmds)):
        return None, m
    return {"vizinho": viz, "teste_tipo": tipo, "teste_cmd": "\n".join(cmds), "teste_contem": json.dumps(contem, ensure_ascii=False),
            "teste_nao_contem": json.dumps(nao, ensure_ascii=False), "teste_resumo": str(d.get("teste_resumo") or "").strip()[:200]}, None


def teste_comandos(c):
    """Comandos que o teste vai rodar (já com as variáveis trocadas)."""
    tipo, fab = c.get("teste_tipo") or "", c.get("fabricante")
    proprios = [x for x in str(c.get("teste_cmd") or "").splitlines() if x.strip()]
    if tipo == "interface":
        cmds = proprios or (["show interfaces {interface} terse"] if fab == "juniper" else ["show interfaces {interface}"])
    elif tipo == "bgp":
        cmds = proprios or (["show bgp neighbor {vizinho}"] if fab == "juniper" else ["show ip bgp summary"])
    elif tipo == "personalizado":
        cmds = proprios
    else:
        cmds = []
    return montar(cmds, c)


def teste_regra(c):
    tipo = c.get("teste_tipo") or ""
    if tipo == "interface":
        return f"Interface {c.get('interface')} deve estar up (status e protocolo)"
    if tipo == "bgp":
        return f"Vizinho BGP {c.get('vizinho')} deve estar Established"
    partes = [f'deve conter "{x}"' for x in c.get("teste_contem") or []] + [f'não deve conter "{x}"' for x in c.get("teste_nao_contem") or []]
    return "A saída " + " e ".join(partes) if partes else "O comando deve rodar sem erro"


def _linha_com(linhas, txt):
    t = (txt or "").lower()
    return next((l.strip() for l in linhas if t and t in l.lower()), None)


def teste_avaliar(c, linhas):
    """(ok, resumo, motivo). linhas = saída de todos os comandos, já em linhas."""
    tipo, fab = c.get("teste_tipo") or "", c.get("fabricante")
    if tipo == "interface":
        itf = (c.get("interface") or "").strip()
        if fab == "juniper":
            for l in linhas:
                t = l.split()
                if len(t) >= 3 and t[0].lower() == itf.lower():
                    ok = t[1].lower() == "up" and t[2].lower() == "up"
                    return ok, f"{t[0]}: admin {t[1]} · link {t[2]}", None if ok else f"Esperado admin up e link up; veio admin {t[1]} e link {t[2]}."
            return False, f"{itf}: não encontrada", f"A interface {itf} não apareceu na saída."
        for l in linhas:
            m = re.search(r"^\s*(\S+) is (.+?), line protocol is (\S+)", l)
            if m:
                ok = m.group(2).strip().lower() == "up" and m.group(3).lower().startswith("up")
                return ok, l.strip()[:160], None if ok else f"Esperado up / up; veio {m.group(2).strip()} / {m.group(3)}."
        return False, f"{itf}: não encontrada", f"Não achei a linha de status da interface {itf} na saída."
    if tipo == "bgp":
        viz = (c.get("vizinho") or "").strip()
        if fab == "juniper":
            m = next((re.search(r"State:\s*(\w+)", l) for l in linhas if re.search(r"State:\s*\w+", l)), None)
            if not m:
                return False, f"BGP {viz}: não encontrado", f"O vizinho {viz} não apareceu na saída."
            ok = m.group(1).lower() == "established"
            return ok, f"BGP {viz} {m.group(1)}", None if ok else f"Esperado Established; veio {m.group(1)}."
        juntas, i = [], 0
        while i < len(linhas):  # IOS quebra a linha quando o endereço é longo: junta com a de baixo
            l = linhas[i]
            if l.strip() and len(l.split()) == 1 and i + 1 < len(linhas):
                juntas.append(l.strip() + " " + linhas[i + 1].strip()); i += 2; continue
            juntas.append(l); i += 1
        for l in juntas:
            t = l.split()
            if t and t[0] == viz:
                ult = t[-1]
                if ult.isdigit():
                    up = t[-2] if len(t) >= 2 else "?"
                    return True, f"BGP {viz} Established · {ult} prefixos · up {up}", None
                est = f"{t[-2]} {ult}" if ult.startswith("(") and len(t) >= 2 else ult
                return False, f"BGP {viz} {est}", f"Esperado Established (número de prefixos na última coluna); veio {est}."
        return False, f"BGP {viz}: não encontrado", f"O vizinho {viz} não apareceu no show ip bgp summary (se ele estiver numa VRF, ajuste o comando do teste)."
    # personalizado
    faltou = [x for x in c.get("teste_contem") or [] if not _linha_com(linhas, x)]
    sobrou = [x for x in c.get("teste_nao_contem") or [] if _linha_com(linhas, x)]
    ok = not faltou and not sobrou
    resumo = (_linha_com(linhas, c.get("teste_resumo")) or (_linha_com(linhas, (c.get("teste_contem") or [""])[0]) if c.get("teste_contem") else None)
              or next((l.strip() for l in linhas if l.strip()), "(sem saída)"))
    motivo = None
    if faltou:
        motivo = "Não encontrou na saída: " + ", ".join(f'"{x}"' for x in faltou) + "."
    if sobrou:
        motivo = (motivo + " " if motivo else "") + "Encontrou o que não devia: " + ", ".join(f'"{x}"' for x in sobrou) + "."
    return ok, resumo[:160], motivo


def teste_executar(c, cred=None):
    cmds = teste_comandos(c)
    if not cmds:
        return {"ok": False, "resumo": "sem teste", "motivo": "Este circuito não tem teste configurado.", "comando": "", "saida": "", "dur_ms": 0}
    t0 = time.time()
    res, err, prompt = api_ssh(c["fabricante"], c["host"], int(c.get("porta") or 22), cmds, cred)
    dur = int((time.time() - t0) * 1000)
    saida = "\n".join(f"{prompt}# {r['command']}\n" + "\n".join(r["lines"]) for r in res) if res else ""
    if err:
        return {"ok": False, "resumo": "sem conexão", "motivo": err, "comando": "\n".join(cmds), "saida": saida, "dur_ms": dur}
    erro_cmd = next((r["error"] for r in res if r.get("error")), None)
    if erro_cmd:
        return {"ok": False, "resumo": "comando recusado", "motivo": erro_cmd, "comando": "\n".join(cmds), "saida": saida, "dur_ms": dur}
    ok, resumo, motivo = teste_avaliar(c, [l for r in res for l in r["lines"]])
    return {"ok": ok, "resumo": resumo, "motivo": motivo, "comando": "\n".join(cmds), "saida": saida, "dur_ms": dur}


# ---------------------------------------------------------------- Cloud: status público da AWS e do Azure (RSS) e da Akamai (Statuspage API)
# Baseado na Cloud Status API do Ricardo (code_cloud_status_rss): lê os RSS públicos, normaliza e guarda histórico.
# O feed do Azure só lista incidentes ativos: quando um some do feed, o Phantom marca como resolvido.
import xml.etree.ElementTree as _ET
from email.utils import parsedate_to_datetime as _rss_data
from html.parser import HTMLParser as _HTMLParser

CLOUD_PROVEDORES = {"aws": "AWS", "azure": "Azure", "akamai": "Akamai"}
_cloud_estado = {p: {"ok": None, "quando": "", "erro": "", "itens": 0} for p in CLOUD_PROVEDORES}
_cloud_coleta = {"rodando": False, "feitos": 0, "total": 0, "quem": "", "inicio": ""}  # rodada em andamento, vista por todos
_cloud_coleta_lock = threading.Lock()
_uma_vez_lock = threading.Lock()
_uma_vez_tab = {}


def uma_vez(chave, fn, reuso=0):
    """Mesma leitura pedida por várias pessoas ao mesmo tempo: só a primeira vai ao equipamento; as outras esperam e recebem
    o mesmo resultado. Com reuso > 0, um resultado com menos de `reuso` segundos também é devolvido sem ler de novo."""
    with _uma_vez_lock:
        e = _uma_vez_tab.get(chave)
        dono = not (e and (not e["ev"].is_set() or (reuso and e["ok"] and time.time() - e["t"] < reuso)))
        if dono:
            if len(_uma_vez_tab) > 200:
                for k in [k for k, v in _uma_vez_tab.items() if v["ev"].is_set() and time.time() - v["t"] > 600]:
                    _uma_vez_tab.pop(k, None)
            e = _uma_vez_tab[chave] = {"ev": threading.Event(), "t": 0, "ok": False, "res": None, "exc": None}
    if not dono:
        e["ev"].wait(600)
        if e["exc"] is not None:
            raise e["exc"]
        return e["res"]
    try:
        e["res"] = fn()
        e["ok"] = True
        return e["res"]
    except Exception as ex:
        e["exc"] = ex
        raise
    finally:
        e["t"] = time.time()
        e["ev"].set()
_cloud_agora = threading.Event()
CLOUD_AWS_SERVICOS = [
    (r"\bamazon ec2\b|\bec2 instance(?:s)?\b|\bec2 api(?:s)?\b", "Amazon EC2"), (r"\bamazon s3\b|\bs3\b", "Amazon S3"),
    (r"\bamazon dynamodb\b|\bdynamodb\b", "Amazon DynamoDB"), (r"\baws lambda\b|\blambda\b", "AWS Lambda"),
    (r"\bamazon kinesis\b|\bkinesis\b", "Amazon Kinesis"), (r"\bamazon cloudwatch\b|\bcloudwatch\b", "Amazon CloudWatch"),
    (r"\bamazon rds\b|\brds\b", "Amazon RDS"), (r"\baws management console\b|\bmanagement console\b", "AWS Management Console"),
    (r"\bamazon vpc\b|\bvpc\b", "Amazon VPC"), (r"\bamazon route 53\b|\broute 53\b", "Amazon Route 53"),
    (r"\bdirect connect\b", "AWS Direct Connect"), (r"\bamazon eks\b|\beks\b", "Amazon EKS"),
]
CLOUD_REGIAO_RX = [r"\b[a-z]{2}-[a-z]+-\d\b", r"\b(?:west|east|north|south|central|oeste|leste|norte|sul)\b", r"\b(?:us|eua|europe|asia|brazil|brasil|africa)\b"]
CLOUD_RESOLVIDO = ["resolved", "mitigated", "completed", "operating normally", "restored", "resolvido", "mitigado", "restaurado", "operando normalmente"]
CLOUD_ATIVO = ["active", "ongoing", "recovering", "currently unavailable", "service disruption", "service impact", "degradation", "elevated latency",
               "increased error", "unavailable", "ativo", "em recuperação", "degradação", "indisponível"]


class _HtmlTexto(_HTMLParser):
    def __init__(self):
        super().__init__(); self.p = []

    def handle_data(self, d):
        if d.strip():
            self.p.append(d.strip())


def _cloud_texto(v):
    if not v:
        return ""
    h = _HtmlTexto()
    try:
        h.feed(v)
    except Exception:  # noqa: BLE001
        return re.sub(r"<[^>]+>", " ", v)
    return re.sub(r"\s+", " ", " ".join(h.p)).strip()


def _cloud_unicos(vs):
    out, vistos = [], set()
    for v in vs:
        v = (v or "").strip()
        if v and v.lower() not in vistos:
            out.append(v); vistos.add(v.lower())
    return out


def _cloud_data(v):
    try:
        d = _rss_data(v)
        if d.tzinfo is None:
            d = d.replace(tzinfo=timezone.utc)
        return d.astimezone(FUSO).strftime("%Y-%m-%d %H:%M:%S")
    except Exception:  # noqa: BLE001
        return ""


def _cloud_status(titulo, desc):
    t = f"{titulo} {desc}".lower()
    if any(x in t for x in CLOUD_RESOLVIDO) and not any(x in t for x in ("ongoing", "active", "recovering", "currently unavailable")):
        return "resolvido"
    if any(x in t for x in CLOUD_ATIVO):
        return "ativo"
    return "?"


def _cloud_sev(titulo, desc):
    t = f"{titulo} {desc}".lower()
    if any(x in t for x in ("critical", "severe", "service disruption", "unavailable", "indisponível")):
        return "critico"
    if any(x in t for x in ("impact", "degradation", "elevated latency", "warning", "degradado", "degradação", "recovering", "recovery", "em recuperação")):
        return "degradacao"
    return "info"


def _cloud_parece_regiao(v):
    return any(re.search(p, v.lower()) for p in CLOUD_REGIAO_RX)


def cloud_parse(xml_txt, prov):
    try:
        raiz = _ET.fromstring(xml_txt)
    except _ET.ParseError:  # HTML sem escape dentro de <description>: protege com CDATA e tenta de novo
        raiz = _ET.fromstring(re.sub(r"<description>(?!\s*<!\[CDATA\[)(.*?)</description>",
                                     lambda m: "<description><![CDATA[" + m.group(1).replace("]]>", "]] >") + "]]></description>", xml_txt, flags=re.S))
    canal = raiz.find("channel")
    if canal is None:
        return []
    ctit = (canal.findtext("title") or prov.upper()).strip()
    out = []
    for it in canal.findall("item"):
        tit = (it.findtext("title") or "").strip()
        desc = _cloud_texto(it.findtext("description") or "")
        cats = [c.text.strip() for c in it.findall("category") if c.text and c.text.strip()]
        guid = (it.findtext("guid") or "").strip()
        regs, svcs = [], []
        if prov == "aws":
            m = re.search(r"\(([^)]+)\)", ctit)
            if m:
                regs.append(m.group(1))
            regs += re.findall(r"\b[a-z]{2}-[a-z]+-\d\b", f"{tit} {desc} {guid}".lower())
            achados = sorted((mm.start(), n) for rx, n in CLOUD_AWS_SERVICOS if (mm := re.search(rx, desc, re.I)))
            svcs = [n for _, n in achados] or ([ctit.replace("Service Status", "").strip()] if ctit else [])
            chave = "aws:" + re.sub(r"_\d+$", "", guid.split("#")[-1]) if guid else f"aws:{tit.lower()}"
        else:
            m = re.search(r"\bin\s+(.+)$", tit, re.I)
            if m:
                regs.append(m.group(1).strip())
            regs += [c for c in cats if _cloud_parece_regiao(c)]
            svcs = [c for c in cats if not _cloud_parece_regiao(c)]
            chave = "azure:" + (guid or tit.lower())
        out.append({"chave": chave[:300], "provedor": prov, "titulo": tit[:400], "descricao": desc[:6000], "link": (it.findtext("link") or "").strip()[:500],
                    "quando": _cloud_data(it.findtext("pubDate")), "regioes": _cloud_unicos(regs)[:30], "servicos": _cloud_unicos(svcs)[:40],
                    "status": _cloud_status(tit, desc), "sev": _cloud_sev(tit, desc)})
    return out


def _cloud_iso(v):
    try:
        return datetime.fromisoformat(v.replace("Z", "+00:00")).astimezone(FUSO).strftime("%Y-%m-%d %H:%M:%S")
    except (AttributeError, ValueError):
        return ""


CLOUD_SP_SEV = {"critical": "critico", "major": "critico", "minor": "degradacao", "none": "info", "maintenance": "info"}


def cloud_statuspage(base, prov):
    """Atlassian Statuspage (Akamai): API pública /api/v2. Traz status, impacto e componentes oficiais."""
    base = base.rstrip("/")
    raiz = base[:base.index("/api/")] if "/api/" in base else base
    inc = json.loads(_cloud_buscar(raiz + "/api/v2/incidents.json"))
    resumo = {}
    try:
        resumo = json.loads(_cloud_buscar(raiz + "/api/v2/summary.json"))
    except Exception:  # noqa: BLE001  (o resumo é só complemento)
        pass
    grupos_nome = {c["id"]: c["name"] for c in resumo.get("components", []) if c.get("group")}
    degradados = [((grupos_nome.get(c.get("group_id")) + " - ") if c.get("group_id") in grupos_nome else "") + c["name"]
                  for c in resumo.get("components", []) if not c.get("group") and c.get("status") not in ("operational", None)]
    out = {}
    for x in inc.get("incidents", []):
        ups = sorted(x.get("incident_updates") or [], key=lambda u: u.get("display_at") or u.get("created_at") or "")
        regs = []
        m = re.search(r"\b(?:in|between)\s+(.+?)(?:\s+regions?)?$", x.get("name") or "", re.I)
        if m:
            regs = [r.strip() for r in re.split(r"\s+and\s+|,", m.group(1)) if r.strip()]
        st = "resolvido" if x.get("status") in ("resolved", "postmortem", "completed") else "ativo"
        upd = [{"quando": _cloud_iso(u.get("display_at") or u.get("created_at")), "titulo": (u.get("status") or "").capitalize(),
                "texto": (u.get("body") or "")[:1500]} for u in ups]
        out[f"{prov}:{x['id']}"] = {
            "chave": f"{prov}:{x['id']}", "provedor": prov, "titulo": (x.get("name") or "")[:400],
            "descricao": "\n\n".join(f"[{u['titulo']}] {u['quando']}\n{u['texto']}" for u in reversed(upd))[:6000],
            "link": (x.get("shortlink") or f"{raiz}/incidents/{x['id']}")[:500], "quando": _cloud_iso(x.get("updated_at")),
            "inicio": _cloud_iso(x.get("started_at") or x.get("created_at")), "fim": _cloud_iso(x.get("resolved_at")) if st == "resolvido" else None,
            "regioes": _cloud_unicos(regs)[:30], "servicos": _cloud_unicos([c.get("name", "") for c in x.get("components") or []])[:40],
            "status": st, "sev": CLOUD_SP_SEV.get(x.get("impact"), "info"), "upd": upd}
    return out, {"indicador": (resumo.get("status") or {}).get("description", ""), "degradados": degradados[:20]}


def cloud_tabela():
    with _db_lock, closing(conectar()) as c, c:
        c.execute("CREATE TABLE IF NOT EXISTS cloud_incidentes(id INTEGER PRIMARY KEY, chave TEXT UNIQUE NOT NULL, provedor TEXT NOT NULL, titulo TEXT, descricao TEXT, "
                  "link TEXT, status TEXT NOT NULL, sev TEXT, regioes TEXT, servicos TEXT, inicio TEXT, atualizado TEXT, resolvido TEXT, visto TEXT, "
                  "atualizacoes TEXT, ack_quando TEXT, ack_usuario TEXT, avisado TEXT)")
        c.execute("CREATE INDEX IF NOT EXISTS ix_cloud_status ON cloud_incidentes(status, atualizado)")


def _cloud_lista(v):
    return [x.strip() for x in re.split(r"[\n,;]+", v or "") if x.strip()]


def cloud_monitorado(regs, svcs, conf=None, titulo=""):
    """(regiões monitoradas afetadas, serviços monitorados afetados). Região citada só no título também conta."""
    conf = conf or cfg()
    mr, ms = _cloud_lista(conf.get("cloud_regioes")), _cloud_lista(conf.get("cloud_servicos"))
    hr = [r for r in regs if any(m.lower() in r.lower() or r.lower() in m.lower() for m in mr)]
    hr += [m for m in mr if titulo and re.search(r"\b" + re.escape(m.lower()) + r"\b", titulo.lower()) and not any(m.lower() in r.lower() for r in hr)]
    hs = [x for x in svcs if any(m.lower() in x.lower() for m in ms)]
    return hr, hs


_saida_ctx = {}


def saida_ssl_ctx():
    """TLS das chamadas para a internet (Cloud, Looking Glass, Domínios e Envio de eventos). Em rede com inspeção SSL, PHANTOM_SAIDA_CA
    aponta o certificado raiz que o proxy usa (.pem ou .cer em Base-64); ele é somado aos certificados confiáveis do sistema."""
    ca = os.environ.get("PHANTOM_SAIDA_CA", "").strip().strip('"')
    if ca not in _saida_ctx:
        ctx = ssl.create_default_context()
        if ca:
            try:
                ctx.load_verify_locations(cafile=ca)
            except (OSError, ssl.SSLError) as ex:
                raise RuntimeError(f"Não consegui ler o certificado de PHANTOM_SAIDA_CA ({ca}): {ex}") from None
        _saida_ctx[ca] = ctx
    return _saida_ctx[ca]


def saida_abrir(req, timeout):
    """Abre uma URL da internet como o httpx faz: proxy só se estiver em variável de ambiente (HTTPS_PROXY/HTTP_PROXY, com NO_PROXY).
    O urlopen padrão, no Windows, também usa o proxy configurado no sistema, que pode fazer inspeção SSL e quebrar o certificado."""
    import urllib.parse
    import urllib.request
    px = urllib.request.getproxies_environment()
    px.pop("no", None)
    if px and urllib.request.proxy_bypass_environment(urllib.parse.urlsplit(req.full_url).hostname or ""):
        px = {}
    op = urllib.request.build_opener(urllib.request.ProxyHandler(px), urllib.request.HTTPSHandler(context=saida_ssl_ctx()))
    return op.open(req, timeout=timeout)


def erro_saida(ex, host=""):
    """Mensagem clara para falha de certificado na saída para a internet."""
    t = str(ex)
    if "CERTIFICATE_VERIFY_FAILED" in t:
        quem = f" de {host}" if host else ""
        return (f"Certificado{quem} não confiável (provável inspeção SSL do proxy da rede). Defina PHANTOM_SAIDA_CA no .env com o certificado raiz "
                f"da inspeção (.pem ou .cer em Base-64). Detalhe: {t[:160]}")
    return f"{type(ex).__name__}: {t[:300]}"


def _cloud_buscar(url):
    import urllib.request
    req = urllib.request.Request(url, headers={"User-Agent": "Phantom-CloudStatus/1.0", "Accept": "application/rss+xml, application/xml, text/xml"})
    with saida_abrir(req, 25) as r:  # proxy só pelo HTTPS_PROXY do ambiente, como o httpx
        return r.read(5 * 1024 * 1024).decode("utf-8", "replace")


def _cloud_aviso(inc, novo):
    """Envio de eventos: só incidente que afeta região ou serviço monitorado."""
    hr, hs = cloud_monitorado(inc["regioes"], inc["servicos"], titulo=inc.get("titulo", ""))
    if not (hr or hs):
        return
    prov = CLOUD_PROVEDORES[inc["provedor"]]
    campos = {"Provedor": prov, "Regiões": ", ".join(inc["regioes"][:8]) or "-", "Serviços": ", ".join(inc["servicos"][:8]) or "-",
              "Monitorado": ", ".join((hr + hs)[:6])}
    if novo:
        webhook_enfileirar("cloud", f"Cloud: {prov} incidente ativo", inc["titulo"][:300], "erro" if inc["sev"] == "critico" else "aviso", campos)
    else:
        webhook_enfileirar("cloud", f"Cloud: {prov} incidente resolvido", inc["titulo"][:300], "info", campos)


def cloud_coletar(quem=""):
    """Uma rodada por vez: se já houver uma em andamento (automática ou de outro usuário), não começa outra."""
    if not _cloud_coleta_lock.acquire(blocking=False):
        return False
    try:
        _cloud_coleta.update({"rodando": True, "feitos": 0, "total": len(CLOUD_PROVEDORES), "quem": quem, "inicio": agora_sp().strftime("%Y-%m-%d %H:%M:%S")})
        _cloud_coletar()
    finally:
        _cloud_coleta.update({"rodando": False})
        _cloud_coleta_lock.release()
    return True


def _cloud_coletar():
    conf = cfg()
    agora_s = agora_sp().strftime("%Y-%m-%d %H:%M:%S")
    for i_prov, prov in enumerate(CLOUD_PROVEDORES):
        _cloud_coleta["feitos"] = i_prov
        with closing(conectar()) as c:  # primeira coleta de cada provedor é só base (não dispara evento)
            primeira = not c.execute("SELECT 1 FROM cloud_incidentes WHERE provedor=? LIMIT 1", (prov,)).fetchone()
        if conf.get(f"cloud_{prov}", "1") != "1":
            _cloud_estado[prov] = {"ok": None, "quando": agora_s, "erro": "desligado", "itens": 0}
            continue
        itens, erros, grupos, extra = [], [], {}, {}
        for url in _cloud_lista(conf.get(f"cloud_{prov}_urls")):
            try:
                if prov == "akamai":
                    g, extra = cloud_statuspage(url, prov)
                    grupos.update(g)
                else:
                    itens += cloud_parse(_cloud_buscar(url), prov)
            except Exception as ex:  # noqa: BLE001
                erros.append(f"{url}: {erro_saida(ex)[:300]}")
        if erros and not (itens or grupos):
            _cloud_estado[prov] = {"ok": False, "quando": agora_s, "erro": "; ".join(erros)[:400], "itens": 0}
            continue  # sem resposta: não marca nada como resolvido
        for it in sorted(itens, key=lambda x: x["quando"]):  # junta as atualizações do mesmo evento (a mais nova por último)
            g = grupos.setdefault(it["chave"], {**it, "upd": []})
            g["upd"].append({"quando": it["quando"], "titulo": it["titulo"], "texto": it["descricao"][:1500]})
            if it["quando"] >= g["quando"]:
                g.update({k: it[k] for k in ("titulo", "descricao", "link", "quando", "status", "sev")})
            g["regioes"] = _cloud_unicos(g["regioes"] + it["regioes"])[:30]
            g["servicos"] = _cloud_unicos(g["servicos"] + it["servicos"])[:40]
        inicio_min = {k: g["inicio"] if g.get("inicio") else min(u["quando"] for u in g["upd"] if u["quando"]) if any(u["quando"] for u in g["upd"]) else g["quando"] for k, g in grupos.items()}
        ontem = (agora_sp() - timedelta(hours=24)).strftime("%Y-%m-%d %H:%M:%S")
        with _db_lock, closing(conectar()) as c, c:
            vistos = set()
            for k, g in grupos.items():
                st = g["status"]
                if st == "?":  # sem palavra-chave: Azure lista só o que está ativo; na AWS, item com mais de 24 h é histórico
                    st = "ativo" if prov == "azure" or g["quando"] >= ontem else "resolvido"
                vistos.add(k)
                r = c.execute("SELECT id, status, atualizado, avisado FROM cloud_incidentes WHERE chave=?", (k,)).fetchone()
                upd = json.dumps(g["upd"][-30:], ensure_ascii=False)
                if not r:
                    avisar = not primeira and st == "ativo"
                    c.execute("INSERT INTO cloud_incidentes(chave, provedor, titulo, descricao, link, status, sev, regioes, servicos, inicio, atualizado, resolvido, visto, atualizacoes, avisado) "
                              "VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                              (k, prov, g["titulo"], g["descricao"], g["link"], st, g["sev"], json.dumps(g["regioes"], ensure_ascii=False),
                               json.dumps(g["servicos"], ensure_ascii=False), inicio_min[k], g["quando"], (g.get("fim") or g["quando"]) if st == "resolvido" else None, agora_s, upd,
                               st if not primeira else "base"))
                    if avisar:
                        _cloud_aviso({**g, "status": st}, True)
                    continue
                resolvido = None if st == "ativo" else ((g.get("fim") or g["quando"]) if r["status"] != "resolvido" else None)
                c.execute("UPDATE cloud_incidentes SET titulo=?, descricao=?, link=?, status=?, sev=?, regioes=?, servicos=?, atualizado=?, visto=?, atualizacoes=?"
                          + (", resolvido=?" if resolvido or st == "ativo" else "") + " WHERE id=?",
                          (g["titulo"], g["descricao"], g["link"], st, g["sev"], json.dumps(g["regioes"], ensure_ascii=False), json.dumps(g["servicos"], ensure_ascii=False),
                           max(g["quando"], r["atualizado"] or ""), agora_s, upd) + ((resolvido,) if resolvido or st == "ativo" else ()) + (r["id"],))
                if r["status"] != st and r["avisado"] != "base":
                    _cloud_aviso({**g, "status": st}, st == "ativo")
            if prov == "azure" and not erros:  # sumiu do feed do Azure = resolvido
                for r in c.execute("SELECT id, chave, titulo, regioes, servicos, sev FROM cloud_incidentes WHERE provedor='azure' AND status='ativo'").fetchall():
                    if r["chave"] not in vistos:
                        c.execute("UPDATE cloud_incidentes SET status='resolvido', resolvido=?, atualizado=? WHERE id=?", (agora_s, agora_s, r["id"]))
                        _cloud_aviso({"provedor": "azure", "titulo": r["titulo"], "regioes": json.loads(r["regioes"] or "[]"),
                                      "servicos": json.loads(r["servicos"] or "[]"), "sev": r["sev"]}, False)
        _cloud_estado[prov] = {"ok": True, "quando": agora_s, "erro": "; ".join(erros)[:400], "itens": len(grupos), **extra}
    batida("cloud", " · ".join(f"{CLOUD_PROVEDORES[p]} {'ok' if e['ok'] else ('desligado' if e['ok'] is None else 'falhou')}" for p, e in _cloud_estado.items()))


def trabalhador_cloud():
    time.sleep(8)
    while True:
        intervalo = 300
        try:
            conf = cfg()
            intervalo = max(1, min(60, int(conf.get("cloud_intervalo_min") or 5))) * 60
            if conf.get("cloud_ativo", "1") == "1":
                cloud_coletar()
            else:
                batida("cloud", "desligado")
        except Exception as ex:  # noqa: BLE001
            batida("cloud", f"erro: {str(ex)[:150]}")
        _cloud_agora.wait(intervalo)
        _cloud_agora.clear()


def _cloud_inc(r, conf):
    regs, svcs = json.loads(r["regioes"] or "[]"), json.loads(r["servicos"] or "[]")
    hr, hs = cloud_monitorado(regs, svcs, conf, r["titulo"] or "")
    fim = r["resolvido"] or (agora_sp().strftime("%Y-%m-%d %H:%M:%S") if r["status"] == "ativo" else r["atualizado"])
    try:
        dur = max(0, int((datetime.fromisoformat(fim) - datetime.fromisoformat(r["inicio"] or fim)).total_seconds()))
    except (TypeError, ValueError):
        dur = 0
    return {"id": r["id"], "provedor": r["provedor"], "titulo": r["titulo"], "status": r["status"], "sev": r["sev"], "regioes": regs, "servicos": svcs,
            "inicio": r["inicio"], "atualizado": r["atualizado"], "resolvido": r["resolvido"], "link": r["link"], "dur_seg": dur,
            "monitorado": hr + hs, "ack": {"quando": r["ack_quando"], "usuario": r["ack_usuario"] or ""} if r["ack_quando"] and r["ack_quando"] >= (r["atualizado"] or "") else None}


def cloud_resumo():
    """Resumo por provedor para a Home: estado do ícone e os incidentes que contam, com um trecho da última nota."""
    conf = cfg()
    if conf.get("cloud_ativo", "1") != "1":
        return None
    tem_mon = bool(_cloud_lista(conf.get("cloud_regioes")) or _cloud_lista(conf.get("cloud_servicos")))
    with closing(conectar()) as c:
        linhas = c.execute("SELECT * FROM cloud_incidentes WHERE status='ativo' ORDER BY atualizado DESC LIMIT 500").fetchall()
    ordem = {"critico": 0, "degradacao": 1, "info": 2}
    out = []
    for p, nome in CLOUD_PROVEDORES.items():
        ligado, f = conf.get(f"cloud_{p}", "1") == "1", _cloud_estado[p]
        incs = []
        for r in (x for x in linhas if x["provedor"] == p):
            i = _cloud_inc(r, conf)
            if i["ack"] or not (i["monitorado"] if tem_mon else i["sev"] != "info"):
                continue
            ups = json.loads(r["atualizacoes"] or "[]")
            nota = (max(ups, key=lambda u: u.get("quando") or "").get("texto") if ups else "") or r["descricao"] or ""
            nota = re.sub(r"\s+", " ", nota).strip()
            incs.append({"id": i["id"], "titulo": i["titulo"], "sev": i["sev"], "inicio": i["inicio"], "atualizado": i["atualizado"],
                         "monitorado": i["monitorado"], "nota": nota[:260] + ("…" if len(nota) > 260 else "")})
        incs.sort(key=lambda x: (ordem.get(x["sev"], 3), x["inicio"] or ""))
        if not ligado:
            est, rot = "ds", "Desligado"
        elif f["ok"] is False:
            est, rot = "al", "Sem resposta"
        elif incs:
            est, rot = "fa", "Incidente"
        elif f.get("degradados"):
            est, rot = "al", "Degradado"
        elif f["ok"] is None:
            est, rot = "ds", "Aguardando consulta"
        else:
            est, rot = "ok", "Operacional"
        out.append({"p": p, "nome": nome, "estado": est, "rotulo": rot, "total": len(incs), "incidentes": incs[:3], "degradados": f.get("degradados", [])[:3]})
    return {"provedores": out, "monitorado": tem_mon}


async def cloud_api(req):
    q = req.query_params
    conf = cfg()
    agora_dt = agora_sp()
    if q.get("tudo"):
        desde = "0000"
    else:
        dias = int(q.get("dias")) if q.get("dias") in ("1", "7", "30") else 7
        desde = (agora_dt - timedelta(days=dias - 1)).replace(hour=0, minute=0, second=0).strftime("%Y-%m-%d %H:%M:%S")
    if q.get("id"):
        with closing(conectar()) as c:
            r = c.execute("SELECT * FROM cloud_incidentes WHERE id=?", (int(q["id"]),)).fetchone()
        if not r:
            return erro("Incidente não encontrado.", 404)
        return j({"ok": True, "incidente": {**_cloud_inc(r, conf), "descricao": r["descricao"], "atualizacoes": json.loads(r["atualizacoes"] or "[]")}})
    with closing(conectar()) as c:
        ativos = [_cloud_inc(r, conf) for r in c.execute("SELECT * FROM cloud_incidentes WHERE status='ativo' ORDER BY atualizado DESC LIMIT 500")]
        hist = [_cloud_inc(r, conf) for r in c.execute("SELECT * FROM cloud_incidentes WHERE status!='ativo' AND COALESCE(resolvido, atualizado) >= ? "
                                                         "ORDER BY COALESCE(resolvido, atualizado) DESC LIMIT 2000", (desde,))]
    ordem = {"critico": 0, "degradacao": 1, "info": 2}
    ativos.sort(key=lambda x: (bool(x["ack"]), not x["monitorado"], ordem.get(x["sev"], 3), x["atualizado"] or ""), reverse=False)
    prov = {}
    for p, nome in CLOUD_PROVEDORES.items():
        a = [x for x in ativos if x["provedor"] == p and not x["ack"]]
        prov[p] = {"nome": nome, "ligado": conf.get(f"cloud_{p}", "1") == "1", "ativos": len(a), "monitorados": sum(1 for x in a if x["monitorado"]),
                   "relevantes": sum(1 for x in a if x["sev"] != "info"),
                   "fonte": _cloud_estado[p], "regioes_afetadas": _cloud_unicos([r for x in a if x["monitorado"] for r in x["regioes"]])[:6]}
    durs = [x["dur_seg"] for x in hist if x["dur_seg"]]
    try:
        resumo = {x["p"]: x for x in (cloud_resumo() or {}).get("provedores", [])}
    except Exception:  # noqa: BLE001
        resumo = {}
    return j({"ok": True, "resumo": resumo, "coleta": dict(_cloud_coleta), "ativo": conf.get("cloud_ativo", "1") == "1", "intervalo_min": int(conf.get("cloud_intervalo_min") or 5),
              "monitorados_cfg": bool(_cloud_lista(conf.get("cloud_regioes")) or _cloud_lista(conf.get("cloud_servicos"))),
              "provedores": prov, "ativos": ativos, "historico": hist, "resolvidos": len(hist), "dur_media": int(sum(durs) / len(durs)) if durs else 0,
              "desde": desde if desde != "0000" else (hist[-1]["inicio"] if hist else "")})


async def cloud_atualizar_api(req):
    if (m := exigir_operador(req)):
        return erro(m, 403)
    if not _cloud_coleta["rodando"]:
        quem = req.state.usuario["usuario"] if req.state.usuario else ""
        _cloud_coleta.update({"rodando": True, "feitos": 0, "total": 0, "quem": quem})  # já aparece para todos antes da thread começar
        threading.Thread(target=cloud_coletar, args=(quem,), daemon=True, name="cloud-manual").start()
    return j({"ok": True, "coleta": dict(_cloud_coleta)})


async def cloud_coleta_api(req):
    erros = "; ".join(f"{CLOUD_PROVEDORES[p]}: {e['erro']}" for p, e in _cloud_estado.items() if e.get("ok") is False and e.get("erro"))
    return j({"ok": True, "coleta": dict(_cloud_coleta), "fonte": {"erro": erros}})


async def cloud_ack_api(req):
    if (m := exigir_operador(req)):
        return erro(m, 403)
    d = await corpo(req)
    with _db_lock, closing(conectar()) as c, c:
        r = c.execute("SELECT titulo FROM cloud_incidentes WHERE id=?", (int(d.get("id") or 0),)).fetchone()
        if not r:
            return erro("Incidente não encontrado.", 404)
        if d.get("remover"):
            c.execute("UPDATE cloud_incidentes SET ack_quando=NULL, ack_usuario=NULL WHERE id=?", (int(d["id"]),))
        else:
            c.execute("UPDATE cloud_incidentes SET ack_quando=?, ack_usuario=? WHERE id=?",
                      (agora_sp().strftime("%Y-%m-%d %H:%M:%S"), (req.state.usuario or {}).get("usuario", ""), int(d["id"])))
    auditar(req, "cloud", "removeu o ACK de um incidente de nuvem" if d.get("remover") else "deu ACK em um incidente de nuvem", r["titulo"][:200], {})
    return j({"ok": True})


async def cloud_config_api(req):
    chaves = ("cloud_ativo", "cloud_intervalo_min", "cloud_aws", "cloud_azure", "cloud_akamai", "cloud_aws_urls", "cloud_azure_urls", "cloud_akamai_urls", "cloud_regioes", "cloud_servicos")
    if req.method == "GET":
        conf = cfg()
        return j({"ok": True, "config": {k: conf.get(k, CFG_PADRAO[k]) for k in chaves}, "fontes": _cloud_estado})
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    novos = {}
    for k in ("cloud_ativo", "cloud_aws", "cloud_azure", "cloud_akamai"):
        if k in d:
            novos[k] = "1" if d[k] in (True, "1", 1) else "0"
    if "cloud_intervalo_min" in d:
        try:
            n = int(d["cloud_intervalo_min"])
        except (TypeError, ValueError):
            return erro("Intervalo inválido.")
        if not 1 <= n <= 60:
            return erro("O intervalo deve ficar entre 1 e 60 minutos.")
        novos["cloud_intervalo_min"] = str(n)
    for k in ("cloud_aws_urls", "cloud_azure_urls", "cloud_akamai_urls"):
        if k in d:
            urls = _cloud_lista(str(d[k]))
            if not urls or any(not re.match(r"^https?://[^\s]+$", u) for u in urls) or len(urls) > 10:
                return erro("Informe de 1 a 10 URLs (http/https), uma por linha.")
            novos[k] = "\n".join(urls)
    for k in ("cloud_regioes", "cloud_servicos"):
        if k in d:
            itens = _cloud_lista(str(d[k]))
            if len(itens) > 100 or any(len(x) > 80 for x in itens):
                return erro("Lista muito grande (máximo 100 itens de até 80 caracteres).")
            novos[k] = "\n".join(itens)
    cfg_salvar(novos)
    auditar(req, "cloud", "alterou a configuração de status das nuvens", "", {k: v for k, v in novos.items() if not k.endswith("_urls")})
    _cloud_agora.set()
    return j({"ok": True})


# ---------------------------------------------------------------- Looking Glass: como a internet enxerga ASNs e prefixos (RIPEstat / RIS)
# Fonte: RIPEstat Data API (pública, sem chave). Coletores RIS da RIPE espalhados pelo mundo.
_lg_estado = {"ok": None, "quando": "", "erro": "", "chamadas": 0}
_lg_agora = threading.Event()
_lg_coleta = {"rodando": False, "feitos": 0, "total": 0, "quem": "", "inicio": ""}  # rodada em andamento, vista por todos
_lg_coleta_lock = threading.Lock()
_lg_nomes_mem = {}


# ---------------------------------------------------------------- Ferramentas de rede (ping, traceroute, DNS e whois, a partir do servidor do Phantom)
FERR_MAX_USUARIO, FERR_MAX_TOTAL = 2, 6
_ferr_jobs = {}
_ferr_lock = threading.Lock()


def ferr_alvo(v):
    """Aceita só IP (v4/v6) ou nome DNS. Nada que comece com '-' ou tenha espaço: nunca vira opção do comando."""
    import ipaddress
    v = str(v or "").strip().rstrip(".")
    try:
        return str(ipaddress.ip_address(v))
    except ValueError:
        pass
    if re.fullmatch(r"(?=.{1,253}$)([A-Za-z0-9_](?:[A-Za-z0-9_-]{0,61}[A-Za-z0-9])?\.)*[A-Za-z0-9_](?:[A-Za-z0-9_-]{0,61}[A-Za-z0-9])?", v):
        return v.lower()
    raise ValueError("Destino inválido: informe um IP ou um nome (exemplo: 8.8.8.8 ou www.xpi.com.br).")


FERR_CONTINUO_SEG = 3600  # ping e TCPing contínuos param sozinhos depois de 1 hora
FERR_ABANDONO_SEG = 90  # execução que ninguém consulta há esse tempo (aba fechada, navegador travado) para sozinha
_ferr_vigia = {"rodando": False}


def ferr_parar_job(job, motivo="Interrompido pelo usuário."):
    job["parar"] = True
    p = job.get("proc")
    if p and p.poll() is None:
        if os.name != "nt":
            import signal
            p.send_signal(signal.SIGINT)  # o ping imprime as estatísticas ao receber Ctrl+C
            threading.Timer(3, lambda: p.poll() is None and p.kill()).start()
        else:
            p.kill()
            job["linhas"].append(motivo)


def _ferr_vigiar():
    while True:
        time.sleep(10)
        try:
            for job in list(_ferr_jobs.values()):
                if not job["fim"] and not job.get("parar") and time.time() - job.get("visto", job["inicio"]) > FERR_ABANDONO_SEG:
                    job["abandonado"] = True
                    ferr_parar_job(job, "Parado automaticamente: a tela que iniciou a execução foi fechada.")
        except Exception:  # noqa: BLE001
            pass


def ferr_vigia_iniciar():
    with _ferr_lock:
        if _ferr_vigia["rodando"]:
            return
        _ferr_vigia["rodando"] = True
    threading.Thread(target=_ferr_vigiar, daemon=True, name="ferramentas-vigia").start()


def _ferr_cmd(tipo, alvo, qtd, continuo=False):
    import shutil
    win = os.name == "nt"
    if tipo == "ping":
        if win:
            return ["ping", "-t", "-w", "2000", alvo] if continuo else ["ping", "-n", str(qtd), "-w", "2000", alvo]
        if not shutil.which("ping"):
            raise RuntimeError("O comando ping não está instalado neste servidor (no Docker, refaça a imagem: ela instala iputils-ping).")
        return ["ping", "-O", "-W", "2", alvo] if continuo else ["ping", "-O", "-c", str(qtd), "-W", "2", alvo]  # -O mostra os pacotes sem resposta
    if win:
        return ["tracert", "-h", "30", "-w", "1500", alvo]
    return ["traceroute", "(ICMP)", alvo]  # no Linux usa a sonda ICMP própria (_ferr_trace), no formato do tracert


def _ferr_trace(jid, alvo, max_saltos=30, sondas=3):
    """Traceroute por ICMP (como o tracert do Windows) usando a mesma sonda do MTR. O traceroute do Linux usa UDP,
    que muitos firewalls e o NAT do Docker Desktop não devolvem; ICMP passa onde o ping passa."""
    import socket
    job = _ferr_jobs[jid]
    out = job["linhas"]

    def nome(ip):  # nome reverso sem limite de tempo: o salto espera a resposta do DNS, como o tracert
        try:
            return socket.gethostbyaddr(ip)[0]
        except OSError:
            return ""
    try:
        try:
            destino = socket.getaddrinfo(alvo, None, socket.AF_INET)[0][4][0]
        except OSError:
            out.append(f"Não foi possível resolver o nome {alvo}.")
            job["rc"] = 1
            return
        rot = alvo if alvo != destino else (nome(destino) or destino)
        out.append(f"Rastreando a rota para {rot} [{destino}]" if rot != destino else f"Rastreando a rota para {destino}")
        out.append(f"com no máximo {max_saltos} saltos:")
        out.append("")
        mudos, chegou = 0, False
        for ttl in range(1, max_saltos + 1):
            if job.get("parar"):
                out.append("Interrompido pelo usuário.")
                break
            tempos, quem = [], ""
            for _ in range(sondas):
                ip, rtt, fim = mtr_sonda(destino, ttl, 1.5)
                if ip:
                    quem = quem or ip
                    chegou = chegou or fim
                    tempos.append("<1 ms" if rtt < 1 else f"{round(rtt)} ms")
                else:
                    tempos.append("*")
            col = "".join(f"{t:>9}" for t in tempos)
            if quem:
                n = nome(quem)
                out.append(f"{ttl:>3}{col}  {n} [{quem}]" if n else f"{ttl:>3}{col}  {quem}")
                mudos = 0
            else:
                out.append(f"{ttl:>3}{col}  Esgotado o tempo limite do pedido.")
                mudos += 1
            if chegou:
                break
            if mudos >= 6:
                out.append("")
                out.append("Sem resposta nos últimos 6 saltos: o caminho a partir daqui não responde a ICMP ou bloqueia o rastreamento.")
                break
        out.append("")
        out.append("Rastreamento concluído." if chegou else "Rastreamento encerrado sem alcançar o destino.")
        job["rc"] = 0
    except Exception as ex:  # noqa: BLE001
        out.append(f"Falha no rastreamento: {type(ex).__name__}: {str(ex)[:200]}")
        job["rc"] = 1
    finally:
        job["fim"] = True
        job["fim_em"] = time.time()


def _ferr_rodar(jid, cmd, limite):
    import subprocess
    job = _ferr_jobs[jid]
    try:
        kw = {"creationflags": 0x08000000} if os.name == "nt" else {}  # Windows: sem abrir janela de console
        p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, **kw)
        job["proc"] = p
        threading.Timer(limite, lambda: p.poll() is None and p.kill()).start()
        enc = "oem" if os.name == "nt" else "utf-8"
        for bruta in iter(p.stdout.readline, b""):
            ln = bruta.decode(enc, "replace").rstrip("\r\n")
            if ln.strip() or (job["linhas"] and job["linhas"][-1].strip()):
                job["linhas"].append(ln[:500])
            if len(job["linhas"]) > 4000:
                p.kill()
                break
        job["rc"] = p.wait()
    except FileNotFoundError:
        job["linhas"].append(f"Comando {cmd[0]} não encontrado neste servidor.")
        job["rc"] = -1
    except Exception as ex:  # noqa: BLE001
        job["linhas"].append(f"Erro: {str(ex)[:200]}")
        job["rc"] = -1
    finally:
        job["fim"] = True
        job["fim_em"] = time.time()


def _ferr_tcping(jid, alvo, porta, qtd, continuo=False):
    """Abre a conexão TCP (handshake) várias vezes e mede o tempo, como o tcping."""
    import socket
    job = _ferr_jobs[jid]
    tempos, env = [], 0
    try:
        try:
            ip = socket.getaddrinfo(alvo, porta, type=socket.SOCK_STREAM)[0][4][0]
        except OSError:
            job["linhas"].append(f"Não consegui resolver {alvo}.")
            job["rc"] = 1
            return
        job["linhas"].append(f"TCPing {alvo}{f' ({ip})' if ip != alvo else ''} porta {porta}/tcp")
        fim_em = time.time() + FERR_CONTINUO_SEG
        i = -1
        while True:
            i += 1
            if not continuo and i >= qtd:
                break
            if continuo and time.time() > fim_em:
                job["linhas"].append("Tempo máximo do modo contínuo atingido (1 hora).")
                break
            if job.get("parar"):
                job["linhas"].append("Interrompido pelo usuário.")
                break
            env += 1
            t0 = time.perf_counter()
            try:
                with socket.create_connection((ip, porta), timeout=2):
                    ms = (time.perf_counter() - t0) * 1000
                tempos.append(ms)
                job["linhas"].append(f"Resposta de {ip}:{porta}: porta aberta, tempo={f'{ms:.2f}'.replace('.', ',')} ms")
            except ConnectionRefusedError:
                job["linhas"].append(f"Resposta de {ip}:{porta}: conexão recusada (porta fechada)")
            except (socket.timeout, TimeoutError):
                job["linhas"].append(f"Sem resposta de {ip}:{porta} (tempo esgotado em 2 s)")
            except OSError as ex:
                job["linhas"].append(f"Falha em {ip}:{porta}: {ex.strerror or ex}")
            job["resumo"] = {"env": env, "rec": len(tempos), **({"min": round(min(tempos), 2), "med": round(sum(tempos) / len(tempos), 2), "max": round(max(tempos), 2)} if tempos else {})}
            if continuo or i < qtd - 1:
                resto = 1 - (time.perf_counter() - t0)
                if resto > 0:
                    time.sleep(resto)
        job["rc"] = 0 if tempos else 1
    finally:
        job["fim"] = True
        job["fim_em"] = time.time()


async def ferr_executar_api(req):
    """POST {ferramenta: ping|traceroute, alvo, quantidade}: começa a execução e devolve o id para acompanhar a saída."""
    b = await corpo(req)
    tipo = b.get("ferramenta")
    if tipo not in ("ping", "traceroute", "tcping", "mtu", "tcptrace", "nping"):
        return erro("Ferramenta inválida.")
    try:
        alvo = ferr_alvo(b.get("alvo"))
        qtd = max(1, min(50 if tipo == "tcping" else 20, int(b.get("quantidade") or 4)))
        porta = int(b.get("porta") or 0)
        modo = str(b.get("modo") or "tcp").lower()
        if modo not in ("tcp", "udp", "icmp"):
            raise ValueError("Modo inválido.")
        if (tipo in ("tcping", "tcptrace") or (tipo == "nping" and modo != "icmp")) and not 1 <= porta <= 65535:
            raise ValueError("Porta inválida: use um número de 1 a 65535.")
        intervalo = min(5.0, max(0.5, float(b.get("intervalo") or 1)))
        continuo = bool(b.get("continuo"))
        try:
            maximo = int(str(b.get("maximo") or "1500").strip())
        except ValueError:
            return erro("Informe o MTU em bytes, só números.")
        if not 576 <= maximo <= 65000:
            return erro("O MTU precisa estar entre 576 e 65000 bytes.")
        if tipo == "mtu":
            _ferr_cmd("ping", alvo, 1)  # confere se o ping existe
            cmd = ["mtu", alvo, str(maximo)]
        elif tipo == "tcptrace":
            cmd = ["tcptraceroute", alvo, str(porta)]
        elif tipo == "nping":
            cmd = ["nping", f"--{modo}"] + (["-p", str(porta)] if modo != "icmp" else []) + (["-c", "0"] if continuo else ["-c", str(qtd)]) + [alvo]
        else:
            cmd = _ferr_cmd(tipo, alvo, qtd, continuo) if tipo != "tcping" else ["tcping", alvo, str(porta)] + (["-t"] if continuo else ["-n", str(qtd)])
    except (ValueError, RuntimeError) as ex:
        return erro(str(ex))
    quem = req.state.usuario["usuario"]
    with _ferr_lock:
        for k in [k for k, v in _ferr_jobs.items() if v["fim"] and time.time() - v.get("fim_em", 0) > 600]:
            _ferr_jobs.pop(k, None)
        ativos = [v for v in _ferr_jobs.values() if not v["fim"]]
        if sum(1 for v in ativos if v["usuario"] == quem) >= FERR_MAX_USUARIO:
            return erro("Você já tem execuções em andamento. Aguarde terminar.", 429)
        if len(ativos) >= FERR_MAX_TOTAL:
            return erro("Muitas execuções em andamento no Phantom agora. Tente de novo em instantes.", 429)
        jid = secrets.token_hex(8)
        _ferr_jobs[jid] = {"usuario": quem, "tipo": tipo, "alvo": alvo, "linhas": [], "fim": False, "rc": None, "inicio": time.time()}
    if tipo == "mtu":
        threading.Thread(target=_ferr_mtu, args=(jid, alvo, maximo), daemon=True, name="mtu").start()
    elif tipo == "tcping":
        threading.Thread(target=_ferr_tcping, args=(jid, alvo, porta, qtd, continuo), daemon=True, name="tcping").start()
    elif tipo == "tcptrace":
        threading.Thread(target=_ferr_tcptrace, args=(jid, alvo, porta), daemon=True, name="tcptrace").start()
    elif tipo == "nping":
        threading.Thread(target=_ferr_nping, args=(jid, alvo, modo, porta, qtd, intervalo, continuo), daemon=True, name="nping").start()
    elif tipo == "traceroute" and os.name != "nt":
        threading.Thread(target=_ferr_trace, args=(jid, alvo), daemon=True, name="traceroute").start()
    else:
        limite = FERR_CONTINUO_SEG if continuo else 60 if tipo == "ping" else 150
        threading.Thread(target=_ferr_rodar, args=(jid, cmd, limite), daemon=True, name="ferramenta").start()
    ferr_vigia_iniciar()
    auditar(req, "ferramentas", f"executou {tipo}" + (" contínuo" if continuo else ""), f"{alvo}:{porta}" if tipo in ("tcping", "tcptrace") or (tipo == "nping" and modo != "icmp") else alvo,
            ({"continuo": True} if continuo else {"quantidade": qtd}) if tipo in ("ping", "tcping") else {"porta": porta} if tipo == "tcptrace"
            else {"modo": modo, "porta": porta, **({"continuo": True} if continuo else {"quantidade": qtd})} if tipo == "nping"
            else None)
    return j({"ok": True, "id": jid, "comando": " ".join(cmd)})


async def ferr_job_api(req):
    jid = req.path_params["jid"]
    job = _ferr_jobs.get(jid)
    if not job or job["usuario"] != req.state.usuario["usuario"]:
        return erro("Execução não encontrada.", 404)
    job["visto"] = time.time()
    desde = max(0, int(req.query_params.get("desde") or 0))
    return j({"ok": True, "abandonado": job.get("abandonado", False), "linhas": job["linhas"][desde:], "total": len(job["linhas"]), "fim": job["fim"], "rc": job["rc"], "resumo": job.get("resumo"),
              "segundos": round((job.get("fim_em") or time.time()) - job["inicio"], 1)})


async def ferr_parar_api(req):
    job = _ferr_jobs.get(req.path_params["jid"])
    if not job or job["usuario"] != req.state.usuario["usuario"]:
        return erro("Execução não encontrada.", 404)
    ferr_parar_job(job)
    return j({"ok": True})


# --- MTR (traceroute contínuo, como o WinMTR): sonda cada salto com TTL crescente, sem parar, e acumula perda e latência
MTR_MAX_SALTOS, MTR_MAX_SEG = 30, 600
_rdns = {}


def _icmp_soma(b):
    if len(b) % 2:
        b += b"\0"
    s = sum(int.from_bytes(b[i:i + 2], "big") for i in range(0, len(b), 2))
    s = (s >> 16) + (s & 0xFFFF)
    s += s >> 16
    return ~s & 0xFFFF


def mtr_sonda(destino, ttl, timeout=1.0):
    """Um eco ICMP com TTL limitado. Devolve (ip que respondeu, rtt em ms, chegou_no_destino) ou (None, None, False) sem resposta."""
    import socket
    import struct
    if os.name == "nt":  # Windows: IcmpSendEcho (iphlpapi), não precisa de administrador
        import ctypes
        from ctypes import wintypes

        class IPOPT(ctypes.Structure):
            _fields_ = [("Ttl", ctypes.c_ubyte), ("Tos", ctypes.c_ubyte), ("Flags", ctypes.c_ubyte), ("OptionsSize", ctypes.c_ubyte), ("OptionsData", ctypes.c_void_p)]

        class ECHO(ctypes.Structure):
            _fields_ = [("Address", ctypes.c_ulong), ("Status", ctypes.c_ulong), ("RoundTripTime", ctypes.c_ulong), ("DataSize", ctypes.c_ushort),
                        ("Reserved", ctypes.c_ushort), ("Data", ctypes.c_void_p), ("Options", IPOPT)]
        icmp = ctypes.WinDLL("iphlpapi.dll")
        icmp.IcmpCreateFile.restype = wintypes.HANDLE
        icmp.IcmpSendEcho.argtypes = [wintypes.HANDLE, ctypes.c_ulong, ctypes.c_void_p, wintypes.WORD, ctypes.POINTER(IPOPT), ctypes.c_void_p, wintypes.DWORD, wintypes.DWORD]
        icmp.IcmpCloseHandle.argtypes = [wintypes.HANDLE]
        h = icmp.IcmpCreateFile()
        try:
            dados = b"Phantom MTR " * 3
            buf = ctypes.create_string_buffer(ctypes.sizeof(ECHO) + len(dados) + 64)
            opt = IPOPT(Ttl=ttl)
            dst = struct.unpack("<L", socket.inet_aton(destino))[0]
            t0 = time.perf_counter()
            n = icmp.IcmpSendEcho(h, dst, dados, len(dados), ctypes.byref(opt), buf, len(buf), int(timeout * 1000))
            if not n:
                return None, None, False
            rep = ECHO.from_buffer(buf)
            if rep.Status not in (0, 11013, 11014, 11003, 11002):  # sucesso, TTL expirado (trânsito/remontagem), host/rede inalcançável
                return None, None, False
            ip = socket.inet_ntoa(struct.pack("<L", rep.Address))
            rtt = rep.RoundTripTime if rep.RoundTripTime else round((time.perf_counter() - t0) * 1000, 1)
            return ip, float(rtt), rep.Status == 0
        finally:
            icmp.IcmpCloseHandle(h)
    import select
    seq = secrets.randbits(16)
    ident = secrets.randbits(16)
    try:  # Linux sem privilégio: socket ICMP de datagrama (o Docker libera pelo ping_group_range); erros de TTL chegam pela fila de erros
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM, socket.IPPROTO_ICMP)
        cru = False
    except PermissionError:
        s = socket.socket(socket.AF_INET, socket.SOCK_RAW, socket.IPPROTO_ICMP)  # como root
        cru = True
    try:
        s.setsockopt(socket.IPPROTO_IP, socket.IP_TTL, ttl)
        if not cru:
            s.setsockopt(socket.IPPROTO_IP, 11, 1)  # IP_RECVERR
        cab = struct.pack("!BBHHH", 8, 0, 0, ident, seq) + b"Phantom MTR!"
        if cru:
            cab = cab[:2] + struct.pack("!H", _icmp_soma(cab)) + cab[4:]
        t0 = time.perf_counter()
        s.sendto(cab, (destino, 0))
        while True:
            resta = timeout - (time.perf_counter() - t0)
            if resta <= 0:
                return None, None, False
            r, _, x = select.select([s], [], [s], resta)
            if not r and not x:
                return None, None, False
            rtt = round((time.perf_counter() - t0) * 1000, 2)
            if not cru:
                try:
                    _, anc, _, _ = s.recvmsg(512, socket.CMSG_SPACE(512), socket.MSG_ERRQUEUE | socket.MSG_DONTWAIT)
                    for nivel, tipo, dado in anc:
                        if nivel == socket.IPPROTO_IP and tipo == 11 and len(dado) >= 24 and dado[4] == 2:  # origem ICMP
                            return socket.inet_ntoa(dado[20:24]), rtt, False
                    continue
                except BlockingIOError:
                    pass
                try:
                    pkt, (ip, _) = s.recvfrom(512)
                except OSError:
                    continue
                if pkt[:1] == b"\0" and struct.unpack("!H", pkt[6:8])[0] == seq:
                    return ip, rtt, True
                continue
            pkt, (ip, _) = s.recvfrom(1500)
            ihl = (pkt[0] & 0xF) * 4
            tp = pkt[ihl]
            if tp == 0 and struct.unpack("!HH", pkt[ihl + 4:ihl + 8]) == (ident, seq):
                return ip, rtt, True
            if tp in (11, 3) and len(pkt) >= ihl + 8 + 28:
                orig = pkt[ihl + 8:]
                oihl = (orig[0] & 0xF) * 4
                if struct.unpack("!HH", orig[oihl + 4:oihl + 8]) == (ident, seq):
                    return ip, rtt, False
    finally:
        s.close()


def _mtr_nome(ip):
    import socket
    v = _rdns.get(ip)
    if v and time.time() - v[1] < 3600:
        return
    _rdns[ip] = ("", time.time())
    try:
        _rdns[ip] = (socket.gethostbyaddr(ip)[0], time.time())
    except OSError:
        pass


def _mtr_rodar(jid, destino, intervalo):
    from concurrent.futures import ThreadPoolExecutor
    job = _ferr_jobs[jid]
    saltos = job["saltos"]
    limite = MTR_MAX_SALTOS
    fim_em = time.time() + MTR_MAX_SEG
    try:
        with ThreadPoolExecutor(max_workers=MTR_MAX_SALTOS, thread_name_prefix="mtr") as pool, ThreadPoolExecutor(max_workers=4) as dns:
            while not job["parar"] and time.time() < fim_em:
                t0 = time.time()
                res = list(pool.map(lambda t: mtr_sonda(destino, t), range(1, limite + 1)))
                for ttl, (ip, rtt, chegou) in enumerate(res, 1):
                    while len(saltos) < ttl:
                        saltos.append({"ip": "", "ips": [], "env": 0, "rec": 0, "ult": None, "min": None, "max": None, "soma": 0.0})
                    h = saltos[ttl - 1]
                    h["env"] += 1
                    if ip:
                        h["rec"] += 1
                        h["ult"] = rtt
                        h["soma"] += rtt
                        h["min"] = rtt if h["min"] is None else min(h["min"], rtt)
                        h["max"] = rtt if h["max"] is None else max(h["max"], rtt)
                        if ip not in h["ips"]:
                            h["ips"].append(ip)
                            if job["nomes"]:
                                dns.submit(_mtr_nome, ip)
                        h["ip"] = ip
                    else:
                        h["ult"] = None
                    if chegou and ttl < limite:
                        limite = ttl  # chegou ao destino: não precisa sondar além
                        del saltos[ttl:]
                        break
                job["ciclos"] += 1
                job["parar"] or time.sleep(max(0.0, intervalo - (time.time() - t0)))
    except Exception as ex:  # noqa: BLE001
        job["erro"] = f"{type(ex).__name__}: {str(ex)[:200]}"
    finally:
        job["fim"] = True
        job["fim_em"] = time.time()


async def ferr_mtr_api(req):
    """POST {alvo, intervalo, nomes}: começa um MTR. Roda até clicar em Parar (no máximo 10 minutos)."""
    import socket
    b = await corpo(req)
    try:
        alvo = ferr_alvo(b.get("alvo"))
    except ValueError as ex:
        return erro(str(ex))
    try:
        destino = (await run_in_threadpool(socket.getaddrinfo, alvo, None, socket.AF_INET))[0][4][0]
    except OSError:
        return erro(f"Não consegui resolver {alvo} para um endereço IPv4.")
    intervalo = min(10.0, max(1.0, float(b.get("intervalo") or 1)))
    quem = req.state.usuario["usuario"]
    with _ferr_lock:
        ativos = [v for v in _ferr_jobs.values() if not v["fim"]]
        if sum(1 for v in ativos if v["usuario"] == quem) >= FERR_MAX_USUARIO:
            return erro("Você já tem execuções em andamento. Pare uma antes de começar outra.", 429)
        if len(ativos) >= FERR_MAX_TOTAL:
            return erro("Muitas execuções em andamento no Phantom agora. Tente de novo em instantes.", 429)
        jid = secrets.token_hex(8)
        _ferr_jobs[jid] = {"usuario": quem, "tipo": "mtr", "alvo": alvo, "destino": destino, "linhas": [], "saltos": [], "ciclos": 0, "parar": False,
                           "nomes": bool(b.get("nomes", True)), "erro": "", "fim": False, "rc": None, "inicio": time.time()}
    threading.Thread(target=_mtr_rodar, args=(jid, destino, intervalo), daemon=True, name="mtr").start()
    ferr_vigia_iniciar()
    auditar(req, "ferramentas", "executou MTR", alvo, {"destino": destino, "intervalo_s": intervalo})
    return j({"ok": True, "id": jid, "destino": destino})


async def ferr_mtr_job_api(req):
    job = _ferr_jobs.get(req.path_params["jid"])
    if not job or job["usuario"] != req.state.usuario["usuario"] or job["tipo"] != "mtr":
        return erro("Execução não encontrada.", 404)
    if req.method == "POST":
        job["parar"] = True
        return j({"ok": True})
    job["visto"] = time.time()
    saltos = [{"n": i, "ip": h["ip"], "nome": (_rdns.get(h["ip"]) or ("",))[0] if h["ip"] else "", "outros": [x for x in h["ips"] if x != h["ip"]][:4],
               "env": h["env"], "rec": h["rec"], "perda": round((h["env"] - h["rec"]) * 100 / h["env"], 1) if h["env"] else 0,
               "ult": h["ult"], "min": h["min"], "max": h["max"], "med": round(h["soma"] / h["rec"], 2) if h["rec"] else None}
              for i, h in enumerate(job["saltos"], 1)]
    return j({"ok": True, "alvo": job["alvo"], "destino": job["destino"], "ciclos": job["ciclos"], "fim": job["fim"], "erro": job["erro"], "abandonado": job.get("abandonado", False),
              "segundos": round((job.get("fim_em") or time.time()) - job["inicio"]), "saltos": saltos})


# --- Multiping: vários destinos ao mesmo tempo, eco ICMP a cada intervalo (mesma sonda do MTR)
MPING_MAX = 50
MPING_HIST = 60


def _mping_rodar(jid, intervalo):
    from concurrent.futures import ThreadPoolExecutor
    job = _ferr_jobs[jid]
    vivos = [a for a in job["alvos"] if a["ip"]]
    fim_em = time.time() + FERR_CONTINUO_SEG
    try:
        with ThreadPoolExecutor(max_workers=max(1, min(MPING_MAX, len(vivos))), thread_name_prefix="mping") as pool:
            while vivos and not job["parar"] and time.time() < fim_em:
                t0 = time.time()
                res = list(pool.map(lambda a: mtr_sonda(a["ip"], 64, 1.0), vivos))
                agora_t = time.time()
                for a, (ip, rtt, chegou) in zip(vivos, res):
                    a["env"] += 1
                    ok = bool(ip and chegou)
                    if ok:
                        a["rec"] += 1
                        a["soma"] += rtt
                        a["min"] = rtt if a["min"] is None else min(a["min"], rtt)
                        a["max"] = rtt if a["max"] is None else max(a["max"], rtt)
                        a["ult"] = rtt
                        a["falhas"] = 0
                    else:
                        a["ult"] = None
                        a["falhas"] += 1
                    estado = "up" if ok else "down"
                    if estado != a["estado"]:
                        if a["estado"]:
                            a["trocas"] += 1
                        a["estado"], a["desde"] = estado, agora_t
                    a["hist"].append(round(rtt, 2) if ok else None)
                    del a["hist"][:-MPING_HIST]
                job["ciclos"] += 1
                job["parar"] or time.sleep(max(0.0, intervalo - (time.time() - t0)))
    except Exception as ex:  # noqa: BLE001
        job["erro"] = f"{type(ex).__name__}: {str(ex)[:200]}"
    finally:
        job["fim"] = True
        job["fim_em"] = time.time()


async def ferr_mping_api(req):
    """POST {alvos (texto, um por linha: destino e nome opcional), intervalo}: começa um multiping. Roda até clicar em Parar (no máximo 1 hora)."""
    import socket
    from concurrent.futures import ThreadPoolExecutor
    b = await corpo(req)
    itens, vistos = [], set()
    for linha in str(b.get("alvos") or "").splitlines():
        partes = linha.strip().split(None, 1)
        if not partes or partes[0].startswith("#"):
            continue
        try:
            alvo = ferr_alvo(partes[0])
        except ValueError:
            return erro(f"Destino inválido: {partes[0][:60]}")
        if alvo in vistos:
            continue
        vistos.add(alvo)
        itens.append((alvo, (partes[1] if len(partes) > 1 else "").strip()[:60]))
    if not itens:
        return erro("Informe pelo menos um destino.")
    if len(itens) > MPING_MAX:
        return erro(f"No máximo {MPING_MAX} destinos por multiping.")
    intervalo = min(10.0, max(1.0, float(b.get("intervalo") or 1)))

    def resolver(alvo):
        try:
            return socket.getaddrinfo(alvo, None, socket.AF_INET)[0][4][0]
        except OSError:
            return ""

    def resolver_todos():
        with ThreadPoolExecutor(max_workers=min(16, len(itens))) as pool:
            return list(pool.map(resolver, [a for a, _ in itens]))
    ips = await run_in_threadpool(resolver_todos)
    quem = req.state.usuario["usuario"]
    with _ferr_lock:
        for k in [k for k, v in _ferr_jobs.items() if v["fim"] and time.time() - v.get("fim_em", 0) > 600]:
            _ferr_jobs.pop(k, None)
        ativos = [v for v in _ferr_jobs.values() if not v["fim"]]
        if sum(1 for v in ativos if v["usuario"] == quem) >= FERR_MAX_USUARIO:
            return erro("Você já tem execuções em andamento. Pare uma antes de começar outra.", 429)
        if len(ativos) >= FERR_MAX_TOTAL:
            return erro("Muitas execuções em andamento no Phantom agora. Tente de novo em instantes.", 429)
        jid = secrets.token_hex(8)
        alvos = [{"alvo": a, "nome": n, "ip": ip, "env": 0, "rec": 0, "soma": 0.0, "min": None, "max": None, "ult": None, "falhas": 0,
                  "estado": "", "desde": None, "trocas": 0, "hist": []} for (a, n), ip in zip(itens, ips)]
        _ferr_jobs[jid] = {"usuario": quem, "tipo": "multiping", "alvo": f"{len(alvos)} destino(s)", "alvos": alvos, "linhas": [], "ciclos": 0,
                           "parar": False, "erro": "", "fim": False, "rc": None, "inicio": time.time()}
    threading.Thread(target=_mping_rodar, args=(jid, intervalo), daemon=True, name="multiping").start()
    ferr_vigia_iniciar()
    auditar(req, "ferramentas", "executou multiping", f"{len(alvos)} destino(s)", {"destinos": [a["alvo"] for a in alvos], "intervalo_s": intervalo})
    return j({"ok": True, "id": jid})


async def ferr_mping_job_api(req):
    job = _ferr_jobs.get(req.path_params["jid"])
    if not job or job["usuario"] != req.state.usuario["usuario"] or job["tipo"] != "multiping":
        return erro("Execução não encontrada.", 404)
    if req.method == "POST":
        job["parar"] = True
        return j({"ok": True})
    job["visto"] = time.time()
    agora_t = job.get("fim_em") or time.time()
    alvos = [{"alvo": a["alvo"], "nome": a["nome"], "ip": a["ip"], "estado": a["estado"] if a["ip"] else "erro", "env": a["env"], "rec": a["rec"],
              "perda": round((a["env"] - a["rec"]) * 100 / a["env"], 1) if a["env"] else 0, "ult": a["ult"], "min": a["min"], "max": a["max"],
              "med": round(a["soma"] / a["rec"], 2) if a["rec"] else None, "falhas": a["falhas"], "trocas": a["trocas"],
              "desde_s": round(agora_t - a["desde"]) if a["desde"] else None, "hist": a["hist"]} for a in job["alvos"]]
    return j({"ok": True, "ciclos": job["ciclos"], "fim": job["fim"], "erro": job["erro"], "abandonado": job.get("abandonado", False), "segundos": round(agora_t - job["inicio"]), "alvos": alvos})


# --- IP Sheet: lista de hosts, cada um com DNS (endereços, nome canônico ou PTR) e alguns pings, no estilo planilha
IPSHEET_MAX = 50


def _ipsheet_host(job, item, pings):
    import ipaddress
    import socket
    alvo = item["host"]
    item["estado"] = "consultando"
    try:
        ipaddress.ip_address(alvo)
        eh_ip = True
    except ValueError:
        eh_ip = False
    if eh_ip:
        item["ips"] = [alvo] if ":" not in alvo else []
        try:
            item["nome"] = socket.gethostbyaddr(alvo)[0]
        except OSError:
            item["nome"] = ""
            item["obs"] = "Sem registro reverso (PTR)"
        if ":" in alvo:
            item["erro"] = "Ping de IPv6 ainda não suportado aqui"
            item["estado"] = "pronto"
            return
    else:
        try:
            nome, _, ips = socket.gethostbyname_ex(alvo)
            item["nome"], item["ips"] = nome, list(dict.fromkeys(ips))  # o Windows às vezes repete os endereços
        except OSError:
            item["erro"] = "Nome não encontrado (sem endereço IPv4)"
            item["estado"] = "pronto"
            return
    destino = item["ips"][0]
    for i in range(pings):
        if job["parar"]:
            break
        ip, rtt, chegou = mtr_sonda(destino, 64, 1.0)
        item["rtts"].append(round(rtt, 1) if ip and chegou else None)
        if i < pings - 1 and ip and chegou:
            time.sleep(0.2)
    item["estado"] = "pronto"


def _ipsheet_rodar(jid, pings):
    from concurrent.futures import ThreadPoolExecutor
    job = _ferr_jobs[jid]
    try:
        with ThreadPoolExecutor(max_workers=max(1, min(25, len(job["itens"]))), thread_name_prefix="ipsheet") as pool:
            list(pool.map(lambda it: job["parar"] or _ipsheet_host(job, it, pings), job["itens"]))
    except Exception as ex:  # noqa: BLE001
        job["erro"] = f"{type(ex).__name__}: {str(ex)[:200]}"
    finally:
        for it in job["itens"]:
            if it["estado"] != "pronto":
                it["estado"] = "parado"
        job["fim"] = True
        job["fim_em"] = time.time()


async def ferr_ipsheet_api(req):
    """POST {hosts (texto, um por linha), pings}: resolve e pinga cada host da lista."""
    b = await corpo(req)
    hosts, vistos = [], set()
    for linha in str(b.get("hosts") or "").splitlines():
        t = linha.strip().split()
        if not t or t[0].startswith("#"):
            continue
        try:
            h = ferr_alvo(t[0])
        except ValueError:
            return erro(f"Host inválido: {t[0][:60]}")
        if h not in vistos:
            vistos.add(h)
            hosts.append(h)
    if not hosts:
        return erro("Informe pelo menos um host.")
    if len(hosts) > IPSHEET_MAX:
        return erro(f"No máximo {IPSHEET_MAX} hosts por consulta.")
    pings = min(10, max(1, int(b.get("pings") or 5)))
    quem = req.state.usuario["usuario"]
    with _ferr_lock:
        for k in [k for k, v in _ferr_jobs.items() if v["fim"] and time.time() - v.get("fim_em", 0) > 600]:
            _ferr_jobs.pop(k, None)
        ativos = [v for v in _ferr_jobs.values() if not v["fim"]]
        if sum(1 for v in ativos if v["usuario"] == quem) >= FERR_MAX_USUARIO:
            return erro("Você já tem execuções em andamento. Pare uma antes de começar outra.", 429)
        if len(ativos) >= FERR_MAX_TOTAL:
            return erro("Muitas execuções em andamento no Phantom agora. Tente de novo em instantes.", 429)
        jid = secrets.token_hex(8)
        _ferr_jobs[jid] = {"usuario": quem, "tipo": "ipsheet", "alvo": f"{len(hosts)} host(s)", "linhas": [], "parar": False, "erro": "", "fim": False,
                           "rc": None, "inicio": time.time(), "pings": pings,
                           "itens": [{"host": h, "estado": "fila", "nome": "", "ips": [], "rtts": [], "erro": "", "obs": ""} for h in hosts]}
    threading.Thread(target=_ipsheet_rodar, args=(jid, pings), daemon=True, name="ipsheet").start()
    ferr_vigia_iniciar()
    auditar(req, "ferramentas", "executou IP Sheet", f"{len(hosts)} host(s)", {"hosts": hosts, "pings": pings})
    return j({"ok": True, "id": jid})


async def ferr_ipsheet_xlsx_api(req):
    """Baixa o resultado do IP Sheet em Excel: um endereço por linha, cores por situação."""
    import io
    from openpyxl import Workbook
    from openpyxl.styles import Alignment, Border, Font, PatternFill, Side
    job = _ferr_jobs.get(req.path_params["jid"])
    if not job or job["usuario"] != req.state.usuario["usuario"] or job["tipo"] != "ipsheet":
        return erro("Resultado não encontrado (expira 10 minutos depois de terminar). Rode a consulta de novo.", 404)
    n = job["pings"]
    wb = Workbook()
    ws = wb.active
    ws.title = "IP Sheet"
    cab = ["Host", "Nome", "Endereços", "Ping"] + [f"RTT {i + 1}" for i in range(n)] + ["Perda %"]
    ws.append(cab)
    fino = Side(style="thin", color="D0D7DE")
    for c in ws[1]:
        c.font = Font(bold=True, color="FFFFFF")
        c.fill = PatternFill("solid", fgColor="1F2937")
        c.alignment = Alignment(horizontal="center", vertical="center")
    cores = {"ok": ("E8F7EC", "1A7F37"), "al": ("FFF6DD", "9A6700"), "fa": ("FDECEC", "CF222E"), "pend": ("F6F8FA", "57606A")}
    for it in job["itens"]:
        r = it["rtts"]
        okc = sum(1 for v in r if v is not None)
        sit = "fa" if it["erro"] else "pend" if not r else "ok" if okc == len(r) else "al" if okc else "fa"
        fundo, cor = cores[sit]
        ips = it["ips"] or [""]
        ini = ws.max_row + 1
        for k, ip in enumerate(ips):
            if k == 0:
                ws.append([it["host"], it["nome"] or it["erro"] or it["obs"], ip, "".join("!" if v is not None else "." for v in r)]
                          + [(r[i] if r[i] is not None else -1) if i < len(r) else None for i in range(n)]
                          + [round((len(r) - okc) * 100 / len(r), 1) if r else None])
            else:
                ws.append([None, None, ip])
        for row in ws.iter_rows(min_row=ini, max_row=ws.max_row):
            for c in row:
                c.fill = PatternFill("solid", fgColor=fundo)
                c.border = Border(top=fino if c.row == ini else None, bottom=fino if c.row == ws.max_row else None)
                c.alignment = Alignment(vertical="center", horizontal="right" if c.column > 4 else "left")
        ws.cell(ini, 1).font = Font(bold=True, color=cor)
        ws.cell(ini, 4).font = Font(name="Consolas", bold=True, color=cor)
        if len(ips) > 1:  # host, nome, ping e tempos ocupam as linhas de todos os endereços
            for col in [1, 2, 4] + list(range(5, 6 + n)):
                ws.merge_cells(start_row=ini, start_column=col, end_row=ws.max_row, end_column=col)
    for i, w in enumerate([28, 34, 18, 10] + [9] * n + [9], 1):
        ws.column_dimensions[ws.cell(1, i).column_letter].width = w
    for row in ws.iter_rows(min_row=2, min_col=5, max_col=4 + n):
        for c in row:
            c.number_format = "0.0"
    ws.freeze_panes = "A2"
    out = io.BytesIO()
    wb.save(out)
    auditar(req, "ferramentas", "exportou IP Sheet", f"{len(job['itens'])} host(s)", None)
    return Response(out.getvalue(), media_type="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet",
                    headers={"Content-Disposition": f'attachment; filename="ip-sheet-{agora_sp().strftime("%Y-%m-%d-%H%M")}.xlsx"', "Cache-Control": "no-store"})


async def ferr_ipsheet_job_api(req):
    job = _ferr_jobs.get(req.path_params["jid"])
    if not job or job["usuario"] != req.state.usuario["usuario"] or job["tipo"] != "ipsheet":
        return erro("Execução não encontrada.", 404)
    if req.method == "POST":
        job["parar"] = True
        return j({"ok": True})
    job["visto"] = time.time()
    return j({"ok": True, "fim": job["fim"], "erro": job["erro"], "abandonado": job.get("abandonado", False), "pings": job["pings"],
              "segundos": round((job.get("fim_em") or time.time()) - job["inicio"]), "itens": job["itens"]})


# --- TCP Traceroute (tcptraceroute / tracetcp / tcproute): SYN para uma porta com TTL crescente
def tcp_escuta_icmp(destino):
    """Windows: socket ICMP cru para receber o 'TTL expirado' dos roteadores (exige administrador). Linux não precisa (fila de erros)."""
    import socket
    if os.name != "nt":
        return None
    try:
        r = socket.socket(socket.AF_INET, socket.SOCK_RAW, socket.IPPROTO_ICMP)
    except OSError as ex:
        raise PermissionError("No Windows, o TCP Traceroute precisa que o Phantom rode como administrador "
                              "(o Windows só entrega as respostas dos roteadores do caminho a programas com essa permissão).") from ex
    u = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        u.connect((destino, 9))
        local = u.getsockname()[0]
    finally:
        u.close()
    r.bind((local, 0))
    r.setblocking(False)
    return r


def tcp_sonda(destino, porta, ttl, timeout=2.0, cru=None):
    """Um SYN com TTL limitado. Devolve (ip que respondeu, rtt ms, estado): estado 'ttl' (roteador no caminho),
    'aberta' (SYN-ACK do destino), 'fechada' (RST do destino), 'inalcancavel' (ICMP unreachable) ou (None, None, None)."""
    import errno
    import select
    import socket
    import struct
    s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    try:
        s.setsockopt(socket.IPPROTO_IP, socket.IP_TTL, ttl)
        if os.name != "nt":
            s.setsockopt(socket.IPPROTO_IP, 11, 1)  # IP_RECVERR: o ICMP do roteador vem na fila de erros
        s.setblocking(False)
        t0 = time.perf_counter()
        s.connect_ex((destino, porta))
        lport = s.getsockname()[1]
        while True:
            resta = timeout - (time.perf_counter() - t0)
            if resta <= 0:
                return None, None, None
            ler = [cru] if cru else []
            r, w, x = select.select(ler, [s], [s], resta)
            rtt = round((time.perf_counter() - t0) * 1000, 2)
            if cru and cru in r:  # Windows: ICMP recebido pelo socket cru; confere se é resposta a este SYN
                try:
                    pkt, (ip, _) = cru.recvfrom(2048)
                except OSError:
                    continue
                ihl = (pkt[0] & 0xF) * 4
                if len(pkt) >= ihl + 8 + 24 and pkt[ihl] in (11, 3):
                    orig = pkt[ihl + 8:]
                    oihl = (orig[0] & 0xF) * 4
                    if orig[9] == 6 and len(orig) >= oihl + 4:
                        sp, dp = struct.unpack("!HH", orig[oihl:oihl + 4])
                        if sp == lport and dp == porta:
                            return ip, rtt, "ttl" if pkt[ihl] == 11 else "inalcancavel"
                continue
            if w or x:
                e = s.getsockopt(socket.SOL_SOCKET, socket.SO_ERROR)
                if e == 0:
                    return destino, rtt, "aberta"
                if e in (errno.ECONNREFUSED, 10061):
                    return destino, rtt, "fechada"
                if os.name != "nt":
                    try:
                        _, anc, _, _ = s.recvmsg(512, socket.CMSG_SPACE(512), socket.MSG_ERRQUEUE | socket.MSG_DONTWAIT)
                        for nivel, tipo, dado in anc:
                            if nivel == socket.IPPROTO_IP and tipo == 11 and len(dado) >= 24 and dado[4] == 2:
                                return socket.inet_ntoa(dado[20:24]), rtt, "ttl" if dado[5] == 11 else "inalcancavel"
                    except (BlockingIOError, OSError):
                        pass
                if os.name == "nt":  # no Windows o erro do connect não diz quem respondeu: espera o ICMP no socket cru
                    if not cru:
                        return None, None, None
                    w = x = []
                    continue
                return None, None, None
    finally:
        s.close()


def _ferr_tcptrace(jid, alvo, porta, max_saltos=30, sondas=3):
    import socket
    job = _ferr_jobs[jid]
    out = job["linhas"]
    cru = None

    def nome(ip):
        try:
            return socket.gethostbyaddr(ip)[0]
        except OSError:
            return ""
    try:
        try:
            destino = socket.getaddrinfo(alvo, porta, socket.AF_INET, socket.SOCK_STREAM)[0][4][0]
        except OSError:
            out.append(f"Não foi possível resolver o nome {alvo}.")
            job["rc"] = 1
            return
        try:
            cru = tcp_escuta_icmp(destino)
        except PermissionError as ex:
            out.append(str(ex))
            job["rc"] = 1
            return
        rot = alvo if alvo != destino else (nome(destino) or destino)
        out.append(f"TCP Traceroute para {rot} [{destino}] porta {porta}/tcp" if rot != destino else f"TCP Traceroute para {destino} porta {porta}/tcp")
        out.append(f"com no máximo {max_saltos} saltos (SYN para a porta {porta}):")
        out.append("")
        mudos, final = 0, None
        for ttl in range(1, max_saltos + 1):
            if job.get("parar"):
                out.append("Interrompido pelo usuário.")
                break
            tempos, quem, estado = [], "", None
            for _ in range(sondas):
                ip, rtt, est = tcp_sonda(destino, porta, ttl, 2.0, cru)
                if ip:
                    quem = quem or ip
                    if est in ("aberta", "fechada"):
                        estado = est
                    tempos.append("<1 ms" if rtt < 1 else f"{round(rtt)} ms")
                else:
                    tempos.append("*")
            col = "".join(f"{t:>9}" for t in tempos)
            if quem:
                n = nome(quem)
                extra = "  porta aberta (SYN-ACK)" if estado == "aberta" else "  porta fechada (RST)" if estado == "fechada" else ""
                out.append((f"{ttl:>3}{col}  {n} [{quem}]" if n else f"{ttl:>3}{col}  {quem}") + extra)
                mudos = 0
            else:
                out.append(f"{ttl:>3}{col}  Esgotado o tempo limite do pedido.")
                mudos += 1
            if estado:
                final = estado
                break
            if mudos >= 6:
                out.append("")
                out.append(f"Sem resposta nos últimos 6 saltos: um firewall no caminho pode estar descartando o SYN para a porta {porta}.")
                break
        out.append("")
        out.append(f"Rastreamento concluído: a porta {porta} está aberta no destino." if final == "aberta"
                   else f"Rastreamento concluído: o destino respondeu, mas a porta {porta} está fechada (RST)." if final == "fechada"
                   else "Rastreamento encerrado sem resposta do destino na porta " + str(porta) + ".")
        job["rc"] = 0
    except Exception as ex:  # noqa: BLE001
        out.append(f"Falha no rastreamento: {type(ex).__name__}: {str(ex)[:200]}")
        job["rc"] = 1
    finally:
        if cru:
            cru.close()
        job["fim"] = True
        job["fim_em"] = time.time()


# --- Nping (como o nping do Nmap, sem privilégio): sondas TCP (handshake), UDP ou ICMP com tempos e resumo
def _ferr_nping(jid, alvo, modo, porta, qtd, intervalo, continuo=False):
    import socket
    job = _ferr_jobs[jid]
    out = job["linhas"]
    tempos, env = [], 0
    fmt = lambda v: f"{v:.2f}".replace(".", ",")  # noqa: E731
    try:
        try:
            ip = socket.getaddrinfo(alvo, None, socket.AF_INET)[0][4][0]
        except OSError:
            out.append(f"Não foi possível resolver o nome {alvo}.")
            job["rc"] = 1
            return
        dst = f"{ip}:{porta}" if modo != "icmp" else ip
        out.append(f"Nping modo {modo.upper()} para {alvo}{f' ({ip})' if ip != alvo else ''}" + (f" porta {porta}/{modo}" if modo != "icmp" else ""))
        out.append("")
        ini = time.perf_counter()
        i = -1
        while True:
            i += 1
            if not continuo and i >= qtd:
                break
            if continuo and time.perf_counter() - ini > FERR_CONTINUO_SEG:
                out.append("Tempo máximo do modo contínuo atingido (1 hora).")
                break
            if job.get("parar"):
                out.append("Interrompido pelo usuário.")
                break
            if len(out) > 3800:  # modo contínuo: mantém a saída dentro do limite de linhas, sem perder o cabeçalho
                del out[2:400]
            env += 1
            t0 = time.perf_counter()
            out.append(f"SENT ({fmt(t0 - ini)}s) {modo.upper()} > {dst}")
            resp, ms = None, None
            if modo == "tcp":
                try:
                    with socket.create_connection((ip, porta), timeout=2):
                        ms = (time.perf_counter() - t0) * 1000
                    resp = "handshake completo, porta aberta (SYN-ACK)"
                except ConnectionRefusedError:
                    ms = (time.perf_counter() - t0) * 1000
                    resp = "conexão recusada, porta fechada (RST)"
                except (socket.timeout, TimeoutError):
                    pass
                except OSError as ex:
                    resp = f"falha: {ex.strerror or ex}"
            elif modo == "udp":
                u = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
                try:
                    u.settimeout(2)
                    u.connect((ip, porta))
                    u.send(b"Phantom nping")
                    dados = u.recv(2048)
                    ms = (time.perf_counter() - t0) * 1000
                    resp = f"resposta UDP com {len(dados)} bytes"
                except (ConnectionRefusedError, ConnectionResetError):  # ICMP port unreachable (Linux / Windows)
                    ms = (time.perf_counter() - t0) * 1000
                    resp = "ICMP port unreachable, porta fechada"
                except (socket.timeout, TimeoutError):
                    pass
                except OSError as ex:
                    resp = f"falha: {ex.strerror or ex}"
                finally:
                    u.close()
            else:
                quem, rtt, chegou = mtr_sonda(ip, 64, 2.0)
                if quem:
                    ms = rtt
                    resp = "ICMP echo reply" if chegou else f"ICMP de {quem} (destino inalcançável)"
            if resp and ms is not None:
                tempos.append(ms)
                out.append(f"RCVD ({fmt(time.perf_counter() - ini)}s) {modo.upper()} {dst}: {resp}, rtt={fmt(ms)} ms")
            elif resp:
                out.append(f"RCVD ({fmt(time.perf_counter() - ini)}s) {modo.upper()} {dst}: {resp}")
            else:
                out.append(f"Sem resposta de {dst} em 2 s" + (" (porta aberta sem responder ou filtrada)" if modo == "udp" else ""))
            job["resumo"] = {"env": env, "rec": len(tempos), **({"min": round(min(tempos), 2), "med": round(sum(tempos) / len(tempos), 2), "max": round(max(tempos), 2)} if tempos else {})}
            if continuo or i < qtd - 1:
                resto = intervalo - (time.perf_counter() - t0)
                if resto > 0:
                    time.sleep(resto)
        out.append("")
        if tempos:
            out.append(f"Max rtt: {fmt(max(tempos))} ms | Min rtt: {fmt(min(tempos))} ms | Avg rtt: {fmt(sum(tempos) / len(tempos))} ms")
        perd = env - len(tempos)
        out.append(f"Pacotes enviados: {env} | Respostas: {len(tempos)} | Perdidos: {perd} ({fmt(perd * 100 / env if env else 0)}%)")
        job["rc"] = 0 if tempos else 1
    except Exception as ex:  # noqa: BLE001
        out.append(f"Falha: {type(ex).__name__}: {str(ex)[:200]}")
        job["rc"] = 1
    finally:
        job["fim"] = True
        job["fim_em"] = time.time()


# --- Multicast (réplica do Multicast Hammer): modo Client entra nos grupos e acompanha o que chega; modo Server gera o fluxo de teste.
# O Server só para operadores, com alerta na tela, taxa limitada e fora de 224.0.0.0/24 (há multicast de produção na rede, como market data).
MC_PPS_MAX, MC_TAM_MAX = 100, 1400


def mc_interfaces():
    import socket
    ips = []
    try:
        u = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        u.connect(("8.8.8.8", 9))
        ips.append(u.getsockname()[0])
        u.close()
    except OSError:
        pass
    try:
        for r in socket.getaddrinfo(socket.gethostname(), None, socket.AF_INET):
            if r[4][0] not in ips and not r[4][0].startswith("127."):
                ips.append(r[4][0])
    except OSError:
        pass
    return ips


def _mc_rodar(jid, porta, iface, unicast):
    """Receptor estilo Multicast Hammer (modo Client): um socket por grupo, bits/s amostrado a cada segundo, perda e SeqErr pela
    sequência dos pacotes PHANTOM-MC, jitter RFC 3550. Roda até Parar, fechar a tela (vigia) ou 1 hora."""
    import select
    import socket
    job = _ferr_jobs[jid]
    G = job["grupos"]
    socks = {}
    ev = lambda tipo, txt: job["eventos"].append({"quando": agora_sp().strftime("%d/%m %H:%M:%S"), "tipo": tipo, "txt": txt})  # noqa: E731
    faixa = G[0]["grupo"] + (f"-{G[-1]['grupo'].rsplit('.', 1)[1]}" if len(G) > 1 else "")
    try:
        for g in G:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM, socket.IPPROTO_UDP)
            s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            if unicast:
                s.bind((iface or "", porta))
            else:
                # Linux filtra pelo destino quando o socket é ligado ao próprio grupo; o Windows filtra pela adesão de cada socket
                s.bind(("" if os.name == "nt" else g["grupo"], porta))
                s.setsockopt(socket.IPPROTO_IP, socket.IP_ADD_MEMBERSHIP, socket.inet_aton(g["grupo"]) + socket.inet_aton(iface or "0.0.0.0"))
            s.setblocking(False)
            socks[s] = g
        ev("LISTEN" if unicast else "JOIN", f"UDP {porta}" if unicast else faixa)
        ini = prox = time.time()
        while time.time() - ini < FERR_CONTINUO_SEG and not job.get("parar"):
            r, _, _ = select.select(list(socks), [], [], 0.25)
            agora_t = time.time()
            for s in r:
                g = socks[s]
                while True:
                    try:
                        dado, (ip, _) = s.recvfrom(65535)
                    except (BlockingIOError, OSError):
                        break
                    if not g["pacotes"]:
                        ev("Receiving", f"{g['grupo']} de {ip}")
                    g["pacotes"] += 1
                    g["bytes"] += len(dado)
                    g["janela"] += len(dado)
                    g["origens"][ip] = g["origens"].get(ip, 0) + 1
                    sq, ts = None, None
                    if dado.startswith(b"PHANTOM-MC "):
                        partes = dado.split(b" ", 3)
                        try:
                            sq = int(partes[1])
                            ts = float(partes[2]) if len(partes) > 2 and b"." in partes[2] else None
                        except ValueError:
                            pass
                    if sq is not None:
                        if g["ult_seq"] is not None and sq <= g["ult_seq"]:
                            g["seqerr"] += 1
                        g["pri"] = sq if g["pri"] is None else min(g["pri"], sq)
                        g["maior"] = sq if g["maior"] is None else max(g["maior"], sq)
                        g["ult_seq"] = sq
                        g["perdidos"] = max(0, g["maior"] - g["pri"] + 1 - g["pacotes"])
                    if g["ult_cheg"] is not None:  # jitter: com o horário de envio no pacote; sem ele, variação do intervalo entre chegadas
                        d = (agora_t - g["ult_cheg"]) - ((ts - g["ult_ts"]) if ts is not None and g["ult_ts"] is not None else g["ult_int"] or 0)
                        g["jitter"] += (abs(d) * 1000 - g["jitter"]) / 16
                        g["ult_int"] = agora_t - g["ult_cheg"]
                    g["ult_cheg"], g["ult_ts"] = agora_t, ts
            if agora_t >= prox + 1:
                seg = agora_t - prox
                job["tempo"].append(agora_sp().strftime("%H:%M:%S"))
                del job["tempo"][:-300]
                for g in G:
                    g["bps"] = round(g["janela"] * 8 / seg)
                    g["serie"].append(g["bps"])
                    del g["serie"][:-300]
                    g["janela"] = 0
                prox = agora_t
        if job.get("abandonado"):
            ev("LEAVE", faixa + " (a tela foi fechada ou atualizada)")
        else:
            ev("LEAVE", faixa)
        job["rc"] = 0
    except OSError as ex:
        job["erro"] = f"{ex.strerror or ex}"
        job["rc"] = 1
    finally:
        for s, g in socks.items():
            if not unicast:
                try:
                    s.setsockopt(socket.IPPROTO_IP, socket.IP_DROP_MEMBERSHIP, socket.inet_aton(g["grupo"]) + socket.inet_aton(iface or "0.0.0.0"))
                except OSError:
                    pass
            s.close()
        for g in G:
            g["bps"] = 0
        job["fim"] = True
        job["fim_em"] = time.time()


def _mc_enviar(jid, porta, iface, ttl, tos, tam, pps, unicast):
    """Modo Server: envia PHANTOM-MC <seq> <horário> para cada grupo (ou destino unicast), na taxa pedida, até Parar ou 1 hora."""
    import socket
    job = _ferr_jobs[jid]
    G = job["grupos"]
    ev = lambda tipo, txt: job["eventos"].append({"quando": agora_sp().strftime("%d/%m %H:%M:%S"), "tipo": tipo, "txt": txt})  # noqa: E731
    faixa = G[0]["grupo"] + (f"-{G[-1]['grupo'].rsplit('.', 1)[1]}" if len(G) > 1 else "")
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM, socket.IPPROTO_UDP)
    try:
        if not unicast:
            s.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_TTL, ttl)
            if iface:
                s.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_IF, socket.inet_aton(iface))
        else:
            s.setsockopt(socket.IPPROTO_IP, socket.IP_TTL, ttl)
            if iface:
                s.bind((iface, 0))
        if tos:
            try:
                s.setsockopt(socket.IPPROTO_IP, socket.IP_TOS, tos)
            except OSError:
                pass  # o Windows ignora ou recusa o TOS por socket
        ev("SEND", f"{faixa} porta {porta}, {pps} pacote(s)/s por {'destino' if unicast else 'grupo'}, {tam} bytes, TTL {ttl}" + (f", TOS {tos}" if tos else ""))
        ini = prox_amostra = time.time()
        prox = time.perf_counter()
        seq = 0
        while time.time() - ini < FERR_CONTINUO_SEG and not job.get("parar"):
            seq += 1
            for g in G:
                cab = f"PHANTOM-MC {seq} {time.time():.6f} ".encode()
                dado = cab + b"x" * max(0, tam - len(cab))
                s.sendto(dado, (g["grupo"], porta))
                g["pacotes"] += 1
                g["bytes"] += len(dado)
                g["janela"] += len(dado)
            agora_t = time.time()
            if agora_t >= prox_amostra + 1:
                seg = agora_t - prox_amostra
                job["tempo"].append(agora_sp().strftime("%H:%M:%S"))
                del job["tempo"][:-300]
                for g in G:
                    g["bps"] = round(g["janela"] * 8 / seg)
                    g["serie"].append(g["bps"])
                    del g["serie"][:-300]
                    g["janela"] = 0
                prox_amostra = agora_t
            prox += 1 / pps
            espera = prox - time.perf_counter()
            if espera > 0:
                time.sleep(espera)
        ev("STOP", faixa + (" (a tela foi fechada ou atualizada)" if job.get("abandonado") else f", {seq} pacote(s) por {'destino' if unicast else 'grupo'}"))
        job["rc"] = 0
    except OSError as ex:
        job["erro"] = f"{ex.strerror or ex}"
        job["rc"] = 1
    finally:
        s.close()
        for g in G:
            g["bps"] = 0
        job["fim"] = True
        job["fim_em"] = time.time()


async def ferr_mc_api(req):
    """POST {tipo: multicast|unicast, grupo (primeiro), quantidade, porta, iface}: recebe o fluxo até Parar (no máximo 1 hora)."""
    import ipaddress
    b = await corpo(req)
    unicast = str(b.get("tipo") or "multicast") == "unicast"
    server = str(b.get("modo") or "client") == "server"
    if server and (m := exigir_operador(req)):
        return erro(m + " O modo Server (enviar) é permitido só para operadores.", 403)
    porta = int(b.get("porta") or 0)
    if not 1 <= porta <= 65535:
        return erro("Porta inválida: use um número de 1 a 65535.")
    grupos = []
    if unicast and server:
        try:
            dst = ipaddress.ip_address(str(b.get("grupo") or "").strip())
        except ValueError:
            return erro("Informe o IP de destino do fluxo unicast.")
        if dst.version != 4 or dst.is_multicast or dst.is_unspecified or str(dst).endswith(".255"):
            return erro("Destino unicast inválido.")
        grupos = [str(dst)]
    elif unicast:
        grupos = [f"UDP {porta}"]
    else:
        try:
            g0 = ipaddress.ip_address(str(b.get("grupo") or "").strip())
        except ValueError:
            return erro("Informe o primeiro grupo como IP multicast, exemplo 239.255.10.10.")
        for i in range(max(1, min(20, int(b.get("quantidade") or 1)))):
            try:
                g = g0 + i
            except (ValueError, ipaddress.AddressValueError):
                return erro("A sequência de grupos passou do fim da faixa multicast.")
            if g.version != 4 or not g.is_multicast:
                return erro("Os grupos precisam ser IPv4 multicast (224.0.0.0 a 239.255.255.255).")
            if server and g in ipaddress.ip_network("224.0.0.0/24"):
                return erro("A faixa 224.0.0.0/24 é reservada ao controle da rede local (OSPF, VRRP, etc.): escolha outro grupo para enviar.")
            grupos.append(str(g))
    iface = str(b.get("iface") or "").strip()
    if iface and iface not in await run_in_threadpool(mc_interfaces):
        return erro("Interface inválida.")
    quem = req.state.usuario["usuario"]
    with _ferr_lock:
        for k in [k for k, v in _ferr_jobs.items() if v["fim"] and time.time() - v.get("fim_em", 0) > 600]:
            _ferr_jobs.pop(k, None)
        ativos = [v for v in _ferr_jobs.values() if not v["fim"]]
        if sum(1 for v in ativos if v["usuario"] == quem) >= FERR_MAX_USUARIO:
            return erro("Você já tem execuções em andamento. Pare uma antes de começar outra.", 429)
        if len(ativos) >= FERR_MAX_TOTAL:
            return erro("Muitas execuções em andamento no Phantom agora. Tente de novo em instantes.", 429)
        jid = secrets.token_hex(8)
        _ferr_jobs[jid] = {"usuario": quem, "tipo": "mcast", "alvo": grupos[0], "linhas": [], "parar": False, "erro": "", "fim": False, "rc": None,
                           "inicio": time.time(), "porta": porta, "eventos": [], "tempo": [], "server": server,
                           "grupos": [{"grupo": g, "pacotes": 0, "bytes": 0, "janela": 0, "bps": 0, "serie": [], "perdidos": 0, "seqerr": 0, "jitter": 0.0,
                                       "pri": None, "maior": None, "ult_seq": None, "ult_cheg": None, "ult_ts": None, "ult_int": None, "origens": {}} for g in grupos]}
    if server:
        ttl = max(1, min(64, int(b.get("ttl") or 8)))
        tos = max(0, min(255, int(b.get("tos") or 0)))
        tam = max(64, min(MC_TAM_MAX, int(b.get("tamanho") or 512)))
        pps = max(1, min(MC_PPS_MAX, int(b.get("pps") or 10)))
        threading.Thread(target=_mc_enviar, args=(jid, porta, iface, ttl, tos, tam, pps, unicast), daemon=True, name="mcast-server").start()
    else:
        threading.Thread(target=_mc_rodar, args=(jid, porta, iface, unicast), daemon=True, name="mcast").start()
    ferr_vigia_iniciar()
    auditar(req, "ferramentas", f"executou multicast ({'enviar' if server else 'receber'})", f"{grupos[0]}:{porta}" if not (unicast and not server) else f"UDP {porta}",
            {"tipo": "unicast" if unicast else "multicast", "grupos": grupos, "interface": iface,
             **({"ttl": ttl, "tos": tos, "tamanho": tam, "pps": pps} if server else {})}, sev="aviso" if server else None)
    return j({"ok": True, "id": jid})


async def ferr_mc_job_api(req):
    job = _ferr_jobs.get(req.path_params["jid"])
    if not job or job["usuario"] != req.state.usuario["usuario"] or job["tipo"] != "mcast":
        return erro("Execução não encontrada.", 404)
    if req.method == "POST":
        job["parar"] = True
        return j({"ok": True})
    job["visto"] = time.time()
    return j({"ok": True, "fim": job["fim"], "erro": job["erro"], "abandonado": job.get("abandonado", False), "porta": job["porta"], "server": job.get("server", False),
              "segundos": round((job.get("fim_em") or time.time()) - job["inicio"]), "eventos": job["eventos"][-100:], "tempo": job["tempo"],
              "grupos": [{"grupo": g["grupo"], "pacotes": g["pacotes"], "bytes": g["bytes"], "bps": g["bps"], "perdidos": g["perdidos"], "seqerr": g["seqerr"],
                          "jitter": round(g["jitter"], 2), "seq": g["pri"] is not None, "origens": list(g["origens"])[:5], "serie": g["serie"]} for g in job["grupos"]]})


async def ferr_interfaces_api(req):
    return j({"ok": True, "interfaces": await run_in_threadpool(mc_interfaces)})


# --- Teste SNMP (v1/v2c e v3 USM com MD5/SHA e AES-128), sem biblioteca externa: BER feito à mão
SNMP_SYS = [("sysName", "1.3.6.1.2.1.1.5.0"), ("sysDescr", "1.3.6.1.2.1.1.1.0"), ("sysObjectID", "1.3.6.1.2.1.1.2.0"),
            ("sysUpTime", "1.3.6.1.2.1.1.3.0"), ("sysContact", "1.3.6.1.2.1.1.4.0"), ("sysLocation", "1.3.6.1.2.1.1.6.0")]


def _ber_len(n):
    if n < 0x80:
        return bytes([n])
    b = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return bytes([0x80 | len(b)]) + b


def _ber(tag, dado):
    return bytes([tag]) + _ber_len(len(dado)) + dado


def _ber_int(v, tag=0x02):
    n = max(1, (v.bit_length() + 8) // 8)
    return _ber(tag, v.to_bytes(n, "big", signed=True))


def _ber_oid(oid):
    p = [int(x) for x in oid.strip(".").split(".")]
    out = bytearray([p[0] * 40 + p[1]])
    for v in p[2:]:
        pedacos = [v & 0x7F]
        v >>= 7
        while v:
            pedacos.insert(0, 0x80 | (v & 0x7F))
            v >>= 7
        out += bytes(pedacos)
    return _ber(0x06, bytes(out))


def _ber_ler(buf, i=0):
    """Devolve (tag, valor bruto, próximo índice)."""
    tag = buf[i]
    n = buf[i + 1]
    i += 2
    if n & 0x80:
        k = n & 0x7F
        n = int.from_bytes(buf[i:i + k], "big")
        i += k
    return tag, buf[i:i + n], i + n


def _ber_filhos(dado):
    i, out = 0, []
    while i < len(dado):
        t, v, i = _ber_ler(dado, i)
        out.append((t, v))
    return out


def _snmp_valor(tag, v):
    if tag == 0x02:
        return int.from_bytes(v, "big", signed=True)
    if tag == 0x04:
        try:
            t = v.decode("utf-8")
            return t if t.isprintable() or "\n" in t or "\r" in t else v.hex(":")
        except UnicodeDecodeError:
            return v.hex(":")
    if tag == 0x06:
        p = [v[0] // 40, v[0] % 40]
        n = 0
        for b in v[1:]:
            n = (n << 7) | (b & 0x7F)
            if not b & 0x80:
                p.append(n)
                n = 0
        return ".".join(map(str, p))
    if tag == 0x40:
        return ".".join(str(b) for b in v)
    if tag in (0x41, 0x42, 0x46):
        return int.from_bytes(v, "big")
    if tag == 0x43:
        cs = int.from_bytes(v, "big")
        d, r = divmod(cs // 100, 86400)
        return f"{d} dia(s) {r // 3600:02d}:{r % 3600 // 60:02d}:{r % 60:02d} ({cs} ticks)"
    if tag == 0x05:
        return None
    return {0x80: "noSuchObject", 0x81: "noSuchInstance", 0x82: "endOfMibView"}.get(tag, v.hex())


def _snmp_pdu(tipo, req_id, oids, nr=0, mr=0):
    vbs = b"".join(_ber(0x30, _ber_oid(o) + b"\x05\x00") for o in oids)
    return _ber(tipo, _ber_int(req_id) + _ber_int(nr) + _ber_int(mr) + _ber(0x30, vbs))


def _snmp_ler_pdu(dado):
    """PDU de resposta -> (erro, índice, [(oid, valor)])."""
    f = _ber_filhos(dado)
    err, idx = _snmp_valor(0x02, f[1][1]), _snmp_valor(0x02, f[2][1])
    vbs = []
    for _, vb in _ber_filhos(f[3][1]):
        (_, oid), (tv, vv) = _ber_filhos(vb)[:2]
        vbs.append((_snmp_valor(0x06, oid), _snmp_valor(tv, vv), tv))
    return err, idx, vbs


def _snmp_cfb():
    """AES-CFB do SNMPv3 (RFC 3826): nas versões novas do cryptography o CFB mudou para o módulo 'decrepit'."""
    try:
        from cryptography.hazmat.decrepit.ciphers.modes import CFB
    except ImportError:
        from cryptography.hazmat.primitives.ciphers.modes import CFB
    return CFB


SNMP_ERROS = {1: "tooBig", 2: "noSuchName", 3: "badValue", 4: "readOnly", 5: "genErr", 6: "noAccess", 16: "authorizationError"}


class SnmpCliente:
    def __init__(self, host, porta=161, versao="2c", community="public", usuario="", auth="none", auth_senha="", priv="none", priv_senha="", timeout=2.0):
        import socket
        self.dst = (socket.getaddrinfo(host, porta, socket.AF_INET, socket.SOCK_DGRAM)[0][4][0], porta)
        self.versao, self.community, self.timeout = versao, community, timeout
        self.usuario, self.auth, self.auth_senha, self.priv, self.priv_senha = usuario, auth, auth_senha, priv, priv_senha
        self.sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.sock.settimeout(timeout)
        self.req = secrets.randbelow(2 ** 30)
        self.engine, self.boots, self.etime, self.t_eng = b"", 0, 0, 0.0
        self.k_auth = self.k_priv = None

    def fechar(self):
        self.sock.close()

    def _troca(self, pacote):
        import socket
        for tentativa in range(2):
            self.sock.sendto(pacote, self.dst)
            try:
                while True:
                    resp, _ = self.sock.recvfrom(65535)
                    return resp
            except (socket.timeout, TimeoutError):
                if tentativa:
                    dica = ("community" if self.versao != "3" else "usuário, senhas e protocolos (com senha de privacidade errada o equipamento costuma só ignorar o pedido)")
                    raise TimeoutError(f"O equipamento não respondeu ao SNMP: confira IP, porta, {dica} e se o ACL do SNMP libera o servidor do Phantom.") from None

    # ---------- v3 (USM)
    def _hash(self):
        import hashlib
        return hashlib.md5 if self.auth == "md5" else hashlib.sha1

    def _chave(self, senha):
        H = self._hash()
        senha_b = senha.encode()
        if len(senha_b) < 8:
            raise ValueError("No SNMPv3 as senhas precisam ter pelo menos 8 caracteres.")
        rep = (senha_b * (1048576 // len(senha_b) + 1))[:1048576]
        ku = H(rep).digest()
        return H(ku + self.engine + ku).digest()

    def _descobrir(self):
        flags = b"\x04"
        msg = _ber(0x30, _ber_int(3) + _ber(0x30, _ber_int(self.req) + _ber_int(65507) + _ber(0x04, flags) + _ber_int(3))
                   + _ber(0x04, _ber(0x30, _ber(0x04, b"") + _ber_int(0) + _ber_int(0) + _ber(0x04, b"") + _ber(0x04, b"") + _ber(0x04, b"")))
                   + _ber(0x30, _ber(0x04, b"") + _ber(0x04, b"") + _snmp_pdu(0xA0, self.req, [])))
        resp = self._troca(msg)
        _, corpo, _ = _ber_ler(resp)
        f = _ber_filhos(corpo)
        usm = _ber_filhos(_ber_ler(f[2][1])[1])
        self.engine = usm[0][1]
        self.boots, self.etime, self.t_eng = _snmp_valor(0x02, usm[1][1]), _snmp_valor(0x02, usm[2][1]), time.time()
        if not self.engine:
            raise ValueError("O equipamento não informou o engineID do SNMPv3.")
        if self.auth != "none":
            self.k_auth = self._chave(self.auth_senha)
            if self.priv != "none":
                self.k_priv = self._chave(self.priv_senha)[:16]

    def _v3(self, pdu):
        import hashlib
        import hmac
        if not self.engine:
            self._descobrir()
        self.req += 1
        etime = self.etime + int(time.time() - self.t_eng)
        flags = (1 if self.auth != "none" else 0) | (2 if self.priv != "none" else 0) | 4
        escopo = _ber(0x30, _ber(0x04, self.engine) + _ber(0x04, b"") + pdu)
        sal = b""
        if self.priv != "none":
            from cryptography.hazmat.primitives.ciphers import Cipher, algorithms
            sal = secrets.token_bytes(8)
            iv = self.boots.to_bytes(4, "big") + etime.to_bytes(4, "big") + sal
            enc = Cipher(algorithms.AES(self.k_priv), _snmp_cfb()(iv)).encryptor()
            escopo = _ber(0x04, enc.update(escopo) + enc.finalize())

        def montar(auth_par):
            usm = _ber(0x30, _ber(0x04, self.engine) + _ber_int(self.boots) + _ber_int(etime) + _ber(0x04, self.usuario.encode()) + _ber(0x04, auth_par) + _ber(0x04, sal))
            return _ber(0x30, _ber_int(3) + _ber(0x30, _ber_int(self.req) + _ber_int(65507) + _ber(0x04, bytes([flags])) + _ber_int(3)) + _ber(0x04, usm) + escopo)
        if self.auth != "none":
            branco = montar(b"\x00" * 12)
            dig = hmac.new(self.k_auth, branco, hashlib.md5 if self.auth == "md5" else hashlib.sha1).digest()[:12]
            msg = montar(dig)
        else:
            msg = montar(b"")
        resp = self._troca(msg)
        _, corpo, _ = _ber_ler(resp)
        f = _ber_filhos(corpo)
        usm = _ber_filhos(_ber_ler(f[2][1])[1])
        dado = f[3]
        if dado[0] == 0x04:  # resposta cifrada
            from cryptography.hazmat.primitives.ciphers import Cipher, algorithms
            iv = _snmp_valor(0x02, usm[1][1]).to_bytes(4, "big") + _snmp_valor(0x02, usm[2][1]).to_bytes(4, "big") + usm[5][1]
            dec = Cipher(algorithms.AES(self.k_priv), _snmp_cfb()(iv)).decryptor()
            claro = dec.update(dado[1]) + dec.finalize()
            _, esc, _ = _ber_ler(claro)
        else:
            esc = dado[1]
        pdu_t, pdu_v = _ber_filhos(esc)[2]
        if pdu_t == 0xA8:  # Report: erro de USM
            vbs = _snmp_ler_pdu(pdu_v)[2]
            oid = vbs[0][0] if vbs else ""
            motivo = {"1.3.6.1.6.3.15.1.1.3.0": "usuário desconhecido", "1.3.6.1.6.3.15.1.1.5.0": "senha de autenticação errada (wrongDigest)",
                      "1.3.6.1.6.3.15.1.1.6.0": "falha ao decifrar (senha de privacidade ou protocolo errado)",
                      "1.3.6.1.6.3.15.1.1.1.0": "nível de segurança não suportado para esse usuário",
                      "1.3.6.1.6.3.15.1.1.2.0": "fora da janela de tempo (notInTimeWindow)"}.get(oid.rsplit(".", 0)[0] if oid else "", oid)
            raise ValueError(f"O equipamento recusou o SNMPv3: {motivo}.")
        return _snmp_ler_pdu(pdu_v)

    # ---------- v1/v2c
    def _v2(self, pdu):
        self.req += 1
        ver = 0 if self.versao == "1" else 1
        resp = self._troca(_ber(0x30, _ber_int(ver) + _ber(0x04, self.community.encode()) + pdu))
        _, corpo, _ = _ber_ler(resp)
        f = _ber_filhos(corpo)
        return _snmp_ler_pdu(f[2][1])

    def pedir(self, tipo, oids, nr=0, mr=0):
        pdu = _snmp_pdu(tipo, self.req + 1, oids, nr, mr)
        return self._v3(pdu) if self.versao == "3" else self._v2(pdu)

    def get(self, oids):
        err, idx, vbs = self.pedir(0xA0, oids)
        if err:
            raise ValueError(f"Erro SNMP: {SNMP_ERROS.get(err, err)}" + (f" no OID {oids[idx - 1]}" if idx else ""))
        return vbs

    def walk(self, raiz, limite=200):
        out, atual = [], raiz
        while len(out) < limite:
            err, _, vbs = self.pedir(0xA1, [atual]) if self.versao == "1" else self.pedir(0xA5, [atual], 0, 20)
            if err:
                break
            fim = False
            for oid, val, tv in vbs:
                if tv == 0x82 or not (oid + ".").startswith(raiz + "."):
                    fim = True
                    break
                out.append((oid, val, tv))
                atual = oid
            if fim or not vbs:
                break
        return out[:limite]


def ferr_snmp(host, porta, versao, community, usuario, auth, auth_senha, priv, priv_senha, oid, interfaces):
    t0 = time.perf_counter()
    c = SnmpCliente(host, porta, versao, community, usuario, auth, auth_senha, priv, priv_senha)
    try:
        sistema = [{"nome": n, "oid": o, "valor": v} for (n, o), (_, v, _) in zip(SNMP_SYS, c.get([o for _, o in SNMP_SYS]))]
        ms = round((time.perf_counter() - t0) * 1000, 1)
        extra = None
        if oid:
            vbs = c.get([oid]) if oid.endswith(".0") else c.walk(oid, 100)
            extra = [{"oid": o, "valor": v if not isinstance(v, bytes) else v.hex()} for o, v, _ in vbs]
        ifs = None
        if interfaces:
            st = {1: "up", 2: "down", 3: "testing", 5: "dormant", 6: "notPresent", 7: "lowerLayerDown"}
            nomes = {o.rsplit(".", 1)[1]: v for o, v, _ in c.walk("1.3.6.1.2.1.31.1.1.1.1", 400)} or {o.rsplit(".", 1)[1]: v for o, v, _ in c.walk("1.3.6.1.2.1.2.2.1.2", 400)}
            desc = {o.rsplit(".", 1)[1]: v for o, v, _ in c.walk("1.3.6.1.2.1.31.1.1.1.18", 400)}
            adm = {o.rsplit(".", 1)[1]: v for o, v, _ in c.walk("1.3.6.1.2.1.2.2.1.7", 400)}
            opr = {o.rsplit(".", 1)[1]: v for o, v, _ in c.walk("1.3.6.1.2.1.2.2.1.8", 400)}
            ifs = [{"indice": int(i), "nome": n, "descricao": desc.get(i, ""), "admin": st.get(adm.get(i), adm.get(i)), "oper": st.get(opr.get(i), opr.get(i))}
                   for i, n in sorted(nomes.items(), key=lambda x: int(x[0]))]
        return {"host": host, "ip": c.dst[0], "porta": porta, "versao": versao, "ms": ms, "sistema": sistema, "oid": oid, "extra": extra, "interfaces": ifs,
                "engine": c.engine.hex() if c.engine else ""}
    finally:
        c.fechar()


# --- Enviar syslog de teste para um coletor (UDP, TCP ou TLS; RFC 5424 ou 3164)
SYSLOG_FAC = {"kern": 0, "user": 1, "daemon": 3, "auth": 4, "syslog": 5, "local0": 16, "local1": 17, "local2": 18, "local3": 19, "local4": 20, "local5": 21, "local6": 22, "local7": 23}
SYSLOG_SEV = ["emerg", "alert", "crit", "err", "warning", "notice", "info", "debug"]


def ferr_syslog_teste(host, porta, proto, formato, facility, sev, texto, ignorar_cert, usuario):
    import socket
    import ssl
    pri = SYSLOG_FAC[facility] * 8 + SYSLOG_SEV.index(sev)
    ident = secrets.token_hex(4)
    msg = f"{texto} [teste Phantom id={ident} usuario={usuario}]"
    nome_host = socket.gethostname()
    if formato == "3164":
        ts = agora_sp().strftime("%b %d %H:%M:%S")
        ts = ts[:4] + " " + ts[5:] if ts[4] == "0" else ts  # RFC 3164: dia com espaço à esquerda
        linha = f"<{pri}>{ts} {nome_host} phantom: {msg}"
    else:
        linha = f"<{pri}>1 {datetime.now(timezone.utc).isoformat(timespec='milliseconds').replace('+00:00', 'Z')} {nome_host} phantom - TESTE - {msg}"
    dado = linha.encode("utf-8")
    ip = socket.getaddrinfo(host, porta, socket.AF_INET)[0][4][0]
    t0 = time.perf_counter()
    det = {}
    if proto == "udp":
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.sendto(dado, (ip, porta))
    else:
        quadro = (f"{len(dado)} ".encode() + dado) if formato == "5424" else dado + b"\n"  # RFC 6587: contagem de octetos (5424) ou quebra de linha
        with socket.create_connection((ip, porta), timeout=5) as s:
            if proto == "tls":
                ctx = ssl.create_default_context(cafile=os.environ.get("PHANTOM_SAIDA_CA") or None)
                if ignorar_cert:
                    ctx.check_hostname = False
                    ctx.verify_mode = ssl.CERT_NONE
                with ctx.wrap_socket(s, server_hostname=host) as t:
                    det = {"tls": t.version(), "cifra": t.cipher()[0] if t.cipher() else ""}
                    t.sendall(quadro)
            else:
                s.sendall(quadro)
    return {"host": host, "ip": ip, "porta": porta, "proto": proto, "formato": formato, "linha": linha, "bytes": len(dado), "id": ident,
            "ms": round((time.perf_counter() - t0) * 1000, 1), **det}


# --- Teste de TLS: quais versões e cifras o servidor aceita
TLS_VERSOES = [("TLS 1.0", "TLSv1"), ("TLS 1.1", "TLSv1_1"), ("TLS 1.2", "TLSv1_2"), ("TLS 1.3", "TLSv1_3")]


def ferr_tls(host, porta, sni):
    import socket
    import ssl
    from concurrent.futures import ThreadPoolExecutor
    ip = socket.getaddrinfo(host, porta, socket.AF_INET, socket.SOCK_STREAM)[0][4][0]
    nome = sni or host

    def tentar(versao, cifra=None):
        ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
        ctx.check_hostname = False
        ctx.verify_mode = ssl.CERT_NONE
        try:
            ctx.set_ciphers((cifra or "ALL") + ":@SECLEVEL=0")
        except ssl.SSLError:
            return {"ok": False, "erro": "cifra não suportada por este servidor Phantom"}
        v = getattr(ssl.TLSVersion, versao)
        try:
            ctx.minimum_version = ctx.maximum_version = v
        except (ValueError, ssl.SSLError):
            return {"ok": False, "erro": "não suportado pelo OpenSSL do Phantom"}
        try:
            ctx.set_alpn_protocols(["h2", "http/1.1"])
        except NotImplementedError:
            pass
        try:
            with socket.create_connection((ip, porta), timeout=5) as s, ctx.wrap_socket(s, server_hostname=nome) as t:
                c = t.cipher()
                return {"ok": True, "cifra": c[0] if c else "", "bits": c[2] if c else None, "alpn": t.selected_alpn_protocol() or ""}
        except ssl.SSLError as ex:
            return {"ok": False, "erro": (ex.reason or str(ex))[:120]}
        except (OSError, TimeoutError) as ex:
            return {"ok": False, "erro": "sem resposta" if isinstance(ex, TimeoutError) else (getattr(ex, "strerror", None) or str(ex))[:120]}
    versoes = []
    with ThreadPoolExecutor(max_workers=4) as pool:
        for (rot, v), r in zip(TLS_VERSOES, pool.map(lambda x: tentar(x[1]), TLS_VERSOES)):
            versoes.append({"versao": rot, **r})
    if not any(v["ok"] for v in versoes):
        raise ValueError(versoes[-1].get("erro") or "O servidor não completou nenhum handshake TLS.")
    # cifras aceitas em TLS 1.2 (a lista do 1.3 é fixa e pequena; mostra a negociada)
    cifras = []
    if next(v for v in versoes if v["versao"] == "TLS 1.2")["ok"]:
        cand = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
        cand.set_ciphers("ALL:@SECLEVEL=0")
        nomes = [c["name"] for c in cand.get_ciphers() if c.get("protocol") in ("TLSv1.2", "TLSv1/SSLv3", "SSLv3", "TLSv1.0")][:60]
        with ThreadPoolExecutor(max_workers=8) as pool:
            for n, r in zip(nomes, pool.map(lambda n: tentar("TLSv1_2", n), nomes)):
                if r["ok"]:
                    fraca = not any(x in n for x in ("GCM", "CHACHA20", "CCM")) or any(x in n for x in ("ADH", "AECDH", "NULL", "anon", "EXPORT", "RC4", "DES"))  # CBC, sem autenticação, RC4, 3DES
                    cifras.append({"nome": n, "bits": r["bits"], "fraca": fraca, "pfs": n.startswith(("ECDHE", "DHE"))})
    avisos = []
    for v in versoes:
        if v["ok"] and v["versao"] in ("TLS 1.0", "TLS 1.1"):
            avisos.append(f"{v['versao']} está habilitado: é obsoleto e deveria ser desligado.")
    if not next(v for v in versoes if v["versao"] == "TLS 1.3")["ok"]:
        avisos.append("TLS 1.3 não está habilitado.")
    if any(c["fraca"] for c in cifras):
        avisos.append("Há cifras legadas aceitas em TLS 1.2 (modo CBC, 3DES ou RC4): o recomendado é só AES-GCM e ChaCha20.")
    return {"host": host, "ip": ip, "porta": porta, "sni": nome, "versoes": versoes, "cifras": cifras, "avisos": avisos}


# --- MTU do caminho: pings com "não fragmentar" e tamanho variável, em busca binária
def _ferr_mtu(jid, alvo, maximo):
    import subprocess
    job = _ferr_jobs[jid]
    win = os.name == "nt"
    kw = {"creationflags": 0x08000000} if win else {}

    def passa(carga):
        if job.get("parar"):
            raise InterruptedError
        cmd = ["ping", "-f", "-l", str(carga), "-n", "1", "-w", "1500", alvo] if win else ["ping", "-M", "do", "-s", str(carga), "-c", "1", "-W", "2", alvo]
        try:
            r = subprocess.run(cmd, capture_output=True, timeout=8, **kw)
        except subprocess.TimeoutExpired:
            return False
        txt = r.stdout.decode("oem" if win else "utf-8", "replace")
        ok = ("TTL=" in txt.upper()) if win else r.returncode == 0
        job["linhas"].append(f"{carga + 28:>5} bytes (carga {carga}): {'passou' if ok else 'não passou'}")
        return ok
    try:
        job["linhas"].append(f"MTU do caminho até {alvo} (pacotes com o bit Don't Fragment)")
        if not passa(0):
            job["linhas"].append("O destino não respondeu nem ao ping pequeno: não dá para medir o MTU (host fora do ar ou ICMP bloqueado).")
            job["rc"] = 1
            return
        lo, hi = 548, maximo - 28  # MTU 576 até o máximo escolhido
        if passa(hi):
            lo = hi
        else:
            if not passa(lo):
                job["linhas"].append("Nem 576 bytes passaram com Don't Fragment: algum equipamento no caminho descarta esse tipo de pacote.")
                job["rc"] = 1
                return
            while hi - lo > 1:
                meio = (lo + hi) // 2
                if passa(meio):
                    lo = meio
                else:
                    hi = meio
        job["resumo"] = {"mtu": lo + 28, "carga": lo}
        job["linhas"].append(f"MTU do caminho: {lo + 28} bytes (maior carga de ping sem fragmentar: {lo}).")
        job["rc"] = 0
    except InterruptedError:
        job["linhas"].append("Interrompido pelo usuário.")
    except FileNotFoundError:
        job["linhas"].append("Comando ping não encontrado neste servidor.")
        job["rc"] = 1
    finally:
        job["fim"] = True
        job["fim_em"] = time.time()


# --- teste HTTP/HTTPS com os tempos separados (DNS, TCP, TLS, primeiro byte)
def ferr_http(url, metodo="GET", ignorar_cert=False, cabecalhos=None, corpo=None, seguir=True, timeout=15, ip_fixo="", ler_corpo=False):
    """Teste HTTP; com cabeçalhos, corpo, ip_fixo e ler_corpo serve também à ferramenta cURL."""
    import http.client
    import socket
    import ssl
    import urllib.parse
    url = url.strip()
    if not re.match(r"(?i)^https?://", url):
        url = "https://" + url
    saltos = []
    host0 = (urllib.parse.urlsplit(url).hostname or "").lower()
    for _ in range(6 if seguir else 1):
        u = urllib.parse.urlsplit(url)
        if u.scheme.lower() not in ("http", "https"):
            raise ValueError("Use um endereço http:// ou https://.")
        host = ferr_alvo(u.hostname or "")
        porta = u.port or (443 if u.scheme.lower() == "https" else 80)
        caminho = (u.path or "/") + (f"?{u.query}" if u.query else "")
        h = {"url": url, "metodo": metodo}
        t0 = time.perf_counter()
        try:
            ip = ip_fixo if ip_fixo and host == host0 else socket.getaddrinfo(host, porta, type=socket.SOCK_STREAM)[0][4][0]
        except OSError as ex:
            h["erro"] = f"Não consegui resolver {host}: {ex.strerror or ex}"
            saltos.append(h)
            break
        t_dns = time.perf_counter()
        h.update(ip=ip, dns_ms=round((t_dns - t0) * 1000, 1))
        try:
            sock = socket.create_connection((ip, porta), timeout=min(10, timeout))
        except OSError as ex:
            h["erro"] = f"Conexão TCP com {ip}:{porta} falhou: {'tempo esgotado' if isinstance(ex, TimeoutError) else ex.strerror or ex}"
            saltos.append(h)
            break
        t_tcp = time.perf_counter()
        h["tcp_ms"] = round((t_tcp - t_dns) * 1000, 1)
        try:
            if u.scheme.lower() == "https":
                ctx = ssl.create_default_context() if not ignorar_cert else ssl._create_unverified_context()
                if not ignorar_cert and os.environ.get("PHANTOM_SAIDA_CA"):
                    ctx = saida_ssl_ctx()
                try:
                    sock = ctx.wrap_socket(sock, server_hostname=host)
                except ssl.SSLCertVerificationError as ex:
                    h["erro"] = f"Certificado não confiável: {ex.verify_message or ex}. Marque Ignorar certificado para testar mesmo assim."
                    saltos.append(h)
                    sock.close()
                    break
                t_tls = time.perf_counter()
                h.update(tls_ms=round((t_tls - t_tcp) * 1000, 1), tls=sock.version(), cifra=(sock.cipher() or ("",))[0])
            else:
                t_tls = t_tcp
            conn = http.client.HTTPConnection(host, porta, timeout=timeout) if u.scheme.lower() == "http" else http.client.HTTPSConnection(host, porta, timeout=timeout)
            conn.sock = sock
            sock.settimeout(timeout)
            env = {"User-Agent": "Phantom-Ferramentas/1.0", "Accept": "*/*", "Connection": "close"}
            for k, v in (cabecalhos or []):
                env = {a: b for a, b in env.items() if a.lower() != k.lower()}
                env[k] = v
            if cabecalhos is not None:
                h["enviados"] = [[k, ("(oculto)" if k.lower() in ("authorization", "proxy-authorization", "cookie", "x-api-key") else v[:300])] for k, v in env.items()]
            conn.request(metodo, caminho, body=corpo, headers=env)
            resp = conn.getresponse()
            t_pb = time.perf_counter()
            corpo_b = b"" if metodo == "HEAD" else resp.read(1024 * 1024)
            if ler_corpo and corpo_b:
                bin_ = b"\x00" in corpo_b[:4096]
                h["corpo_bin"] = bin_
                if not bin_:
                    cs = (re.search(r"charset=([\w-]+)", resp.getheader("Content-Type") or "") or [None, "utf-8"])[1]
                    try:
                        txt = corpo_b[:256 * 1024].decode(cs, "replace")
                    except LookupError:
                        txt = corpo_b[:256 * 1024].decode("utf-8", "replace")
                    h["corpo"], h["corpo_cortado"] = txt, len(corpo_b) > 256 * 1024
            t_fim = time.perf_counter()
            h.update(status=resp.status, motivo=resp.reason, http=f"HTTP/{resp.version / 10:.1f}", primeiro_byte_ms=round((t_pb - t_tls) * 1000, 1),
                     download_ms=round((t_fim - t_pb) * 1000, 1), total_ms=round((t_fim - t0) * 1000, 1), bytes=len(corpo_b),
                     cabecalhos=[[k, v[:300]] for k, v in resp.getheaders()][:60])
            conn.close()
        except (OSError, http.client.HTTPException) as ex:
            h["erro"] = f"Falha na conversa HTTP: {ex}"
            saltos.append(h)
            break
        saltos.append(h)
        loc = resp.getheader("Location")
        if seguir and resp.status in (301, 302, 303, 307, 308) and loc:
            url = urllib.parse.urljoin(url, loc)
            if resp.status == 303 or (resp.status in (301, 302) and metodo not in ("GET", "HEAD")):
                metodo, corpo = "GET", None
            continue
        break
    return saltos


# --- certificado SSL/TLS de um host:porta
def _cert_info(der):
    import ssl
    import tempfile
    f = tempfile.NamedTemporaryFile("w", suffix=".pem", delete=False)
    try:
        f.write(ssl.DER_cert_to_PEM_cert(der))
        f.close()
        d = ssl._ssl._test_decode_cert(f.name)
    finally:
        try:
            os.unlink(f.name)
        except OSError:
            pass
    nome = lambda t: ", ".join(f"{k}={v}" for rdn in t for k, v in rdn)  # noqa: E731
    cn = lambda t: next((v for rdn in t for k, v in rdn if k == "commonName"), "")  # noqa: E731
    fim = datetime.strptime(d["notAfter"], "%b %d %H:%M:%S %Y %Z")
    ini = datetime.strptime(d["notBefore"], "%b %d %H:%M:%S %Y %Z")
    import hashlib
    return {"cn": cn(d.get("subject", ())), "assunto": nome(d.get("subject", ())), "emissor": nome(d.get("issuer", ())), "emissor_cn": cn(d.get("issuer", ())),
            "inicio": ini.strftime("%Y-%m-%d %H:%M"), "fim": fim.strftime("%Y-%m-%d %H:%M"), "dias": (fim - datetime.utcnow()).days,
            "san": [v for _, v in d.get("subjectAltName", ())][:100], "serial": d.get("serialNumber", ""),
            "sha256": hashlib.sha256(der).hexdigest().upper(), "autoassinado": d.get("subject") == d.get("issuer")}


def ferr_cert(host, porta, sni=""):
    import socket
    import ssl
    sni = sni or host
    ctx = ssl._create_unverified_context()
    with socket.create_connection((host, porta), timeout=10) as raw:
        with ctx.wrap_socket(raw, server_hostname=sni) as s:
            cadeia = [_cert_info(c) for c in s.get_unverified_chain()]
            versao, cifra = s.version(), s.cipher()
    confia, motivo = True, ""
    try:
        vctx = saida_ssl_ctx() if os.environ.get("PHANTOM_SAIDA_CA") else ssl.create_default_context()
        with socket.create_connection((host, porta), timeout=10) as raw, vctx.wrap_socket(raw, server_hostname=sni):
            pass
    except ssl.SSLCertVerificationError as ex:
        confia, motivo = False, ex.verify_message or str(ex)
    except (OSError, ssl.SSLError) as ex:
        confia, motivo = False, str(ex)[:200]
    return {"host": host, "porta": porta, "sni": sni, "tls": versao, "cifra": cifra[0] if cifra else "", "bits": cifra[2] if cifra else None,
            "confiavel": confia, "motivo": motivo, "cadeia": cadeia}


# --- NTP (SNTP): diferença de horário, atraso e stratum
def ferr_ntp(servidor):
    import socket
    import struct
    EPOCA = 2208988800
    pkt = bytearray(48)
    pkt[0] = 0x23  # LI 0, versão 4, modo cliente
    t1 = time.time()
    pkt[40:48] = struct.pack("!II", int(t1) + EPOCA, int((t1 % 1) * 2 ** 32))
    with socket.socket(socket.AF_INET6 if ":" in servidor else socket.AF_INET, socket.SOCK_DGRAM) as s:
        s.settimeout(4)
        s.sendto(bytes(pkt), (servidor, 123))
        d, end = s.recvfrom(512)
    t4 = time.time()
    ts = lambda o: struct.unpack("!I", d[o:o + 4])[0] - EPOCA + struct.unpack("!I", d[o + 4:o + 8])[0] / 2 ** 32  # noqa: E731
    t2, t3 = ts(32), ts(40)
    stratum = d[1]
    ref = d[12:16]
    ref_id = ref.decode("ascii", "replace").strip("\0") if stratum <= 1 else socket.inet_ntoa(ref)
    return {"servidor": servidor, "ip": end[0], "stratum": stratum, "referencia": ref_id, "offset_ms": round(((t2 - t1) + (t3 - t4)) / 2 * 1000, 2),
            "atraso_ms": round(((t4 - t1) - (t3 - t2)) * 1000, 2), "hora_servidor": datetime.fromtimestamp(t3, FUSO).strftime("%d/%m/%Y %H:%M:%S"),
            "versao": (d[0] >> 3) & 7, "leap": d[0] >> 6}


# --- banner do serviço (a primeira coisa que o serviço envia ao conectar)
def ferr_banner(host, porta):
    import socket
    t0 = time.perf_counter()
    with socket.create_connection((host, porta), timeout=8) as s:
        ms = round((time.perf_counter() - t0) * 1000, 1)
        s.settimeout(4)
        dados = b""
        try:
            while len(dados) < 2048:
                parte = s.recv(2048 - len(dados))
                if not parte:
                    break
                dados += parte
                s.settimeout(0.6)  # depois da primeira parte, espera pouco pelo resto
        except (TimeoutError, socket.timeout):
            pass
    txt = dados.decode("utf-8", "replace")
    txt = "".join(c if c.isprintable() or c in "\r\n\t" else "·" for c in txt)
    return {"host": host, "porta": porta, "conexao_ms": ms, "banner": txt, "bytes": len(dados)}


# --- propagação DNS: o mesmo nome em vários servidores, comparando as respostas
DNS_PUBLICOS = [("8.8.8.8", "Google"), ("1.1.1.1", "Cloudflare"), ("208.67.222.222", "OpenDNS")]


def ferr_propagacao(nome, tipo):
    from concurrent.futures import ThreadPoolExecutor
    srvs = [(ip, "Sistema") for ip in dns_servidores_sistema()]
    with closing(conectar()) as c:
        srvs += [(r["host"], r["nome"]) for r in c.execute("SELECT nome, host FROM dns_servidores ORDER BY nome") if re.fullmatch(r"[\d.]+|[0-9a-fA-F:]+", r["host"] or "")]
    srvs += DNS_PUBLICOS
    aut = []
    if srvs:  # servidores autoritativos da zona: procura NS subindo pelos rótulos do nome
        partes = nome.strip(".").split(".")
        for i in range(len(partes) - 1):
            zona = ".".join(partes[i:])
            try:
                r = dns_consultar(zona, "NS", srvs[0][0], 3)
            except OSError:
                break
            nss = [x["valor"].rstrip(".") for x in r["registros"] if x["tipo"] == "NS" and x["secao"] == "resposta"]
            if nss:
                for ns in nss[:4]:
                    try:
                        ips = [x["valor"] for x in dns_consultar(ns, "A", srvs[0][0], 3)["registros"] if x["tipo"] == "A"]
                        if ips:
                            aut.append((ips[0], f"Autoritativo {ns}"))
                    except OSError:
                        pass
                break
    vistos, lista = set(), []
    for ip, rot in srvs + aut:
        if ip not in vistos:
            vistos.add(ip)
            lista.append((ip, rot, (ip, rot) in aut))

    def um(item):
        ip, rot, eh_aut = item
        try:
            r = dns_consultar(nome, tipo, ip, 3)
            resp = [x for x in r["registros"] if x["secao"] == "resposta"]
            # cadeia de CNAME a partir do nome consultado (ex.: www -> CDN); só quando o tipo pedido não é o próprio CNAME
            cadeia, atual = [], nome.strip(".").lower()
            if tipo != "CNAME":
                for _ in range(10):
                    prox = next((x["valor"].rstrip(".") for x in resp if x["tipo"] == "CNAME" and x["nome"].rstrip(".").lower() == atual), None)
                    if not prox or prox.lower() in cadeia:
                        break
                    cadeia.append(prox.lower())
                    atual = prox.lower()
            vals = sorted(set(x["valor"] for x in resp if x["tipo"] == tipo))  # sem repetidos (o DNS do Docker às vezes repete)
            ttls = [x["ttl"] for x in resp if x["tipo"] == tipo] or [x["ttl"] for x in resp if x["tipo"] == "CNAME"]
            return {"servidor": ip, "rotulo": rot, "rcode": r["rcode"], "valores": vals, "cname": cadeia, "ttl": min(ttls) if ttls else None,
                    "ms": r["ms"], "autoritativa": r["autoritativa"], "eh_aut": eh_aut}
        except (OSError, TimeoutError) as ex:
            return {"servidor": ip, "rotulo": rot, "eh_aut": eh_aut, "erro": "sem resposta" if isinstance(ex, TimeoutError) else str(ex)[:120]}
    with ThreadPoolExecutor(max_workers=12) as pool:
        res = list(pool.map(um, lista))

    def chave(r):  # com CNAME, o que vale é o destino do primeiro salto (os IPs finais de uma CDN variam por resolvedor)
        return ("cname", r["cname"][0]) if r.get("cname") else ("valores", r["rcode"], tuple(r["valores"]))
    ok = [r for r in res if "erro" not in r]
    grupos = {}
    for r in ok:
        grupos.setdefault(chave(r), []).append(r)
    auts = [r for r in ok if r["eh_aut"]]
    if auts:  # a referência é a resposta do autoritativo (a mais comum entre eles, se divergirem)
        ga = {}
        for r in auts:
            ga.setdefault(chave(r), []).append(r)
        ref = max(ga, key=lambda k: len(ga[k]))
    else:
        ref = max(grupos, key=lambda k: len(grupos[k])) if grupos else None
    cdn = False
    for r in ok:
        r["diverge"] = chave(r) != ref
        # mesma cadeia de CNAME, mas IPs finais diferentes entre resolvedores: comportamento normal de CDN
        if r.get("cname") and r["valores"] and not r["diverge"]:
            sets = {tuple(x["valores"]) for x in grupos.get(chave(r), []) if x["valores"]}
            r["cdn"] = len(sets) > 1
            cdn = cdn or r["cdn"]
    return {"nome": nome, "tipo": tipo, "resultados": res, "respostas_diferentes": len(grupos), "referencia": "autoritativo" if auts else "maioria",
            "divergentes": sum(1 for r in ok if r["diverge"]), "cdn": cdn, "cname": ref[1] if ref and ref[0] == "cname" else ""}


# --- IP público de saída
def ferr_ip_publico():
    import urllib.request
    out = {}
    for rot, url in (("https", "https://checkip.amazonaws.com"), ("https2", "https://api.ipify.org")):
        try:
            with saida_abrir(urllib.request.Request(url, headers={"User-Agent": "Phantom-Ferramentas/1.0"}), 10) as r:
                v = r.read(100).decode("ascii", "replace").strip()
            if re.fullmatch(r"[\d.]+|[0-9a-fA-F:]+", v):
                out[rot] = v
        except Exception as ex:  # noqa: BLE001
            out[rot + "_erro"] = erro_saida(ex, url.split("/")[2])
    try:
        r = dns_consultar("myip.opendns.com", "A", "208.67.222.222", 4)
        out["dns"] = next((x["valor"] for x in r["registros"] if x["tipo"] == "A"), "")
    except (OSError, TimeoutError) as ex:
        out["dns_erro"] = "OpenDNS não respondeu na porta 53" if isinstance(ex, TimeoutError) else str(ex)[:120]
    out["proxy"] = bool(urllib.request.getproxies_environment().get("https"))
    return out


# --- fabricante pelo MAC (OUI)
_oui_cache = {}


def ferr_mac(texto):
    import urllib.error
    import urllib.request
    macs = []
    for linha in re.split(r"[\r\n,;]+", texto or ""):
        h = re.sub(r"[:\-. ]", "", linha.strip()).upper()
        if re.fullmatch(r"[0-9A-F]{6}|[0-9A-F]{12}", h):  # MAC completo ou só o OUI (3 primeiros octetos)
            if h not in macs:
                macs.append(h)
            continue
        for t in re.findall(r"[0-9A-Fa-f]{2}(?:[:\-. ]?[0-9A-Fa-f]{2}){5}|[0-9A-Fa-f]{4}\.[0-9A-Fa-f]{4}\.[0-9A-Fa-f]{4}", linha):
            h = re.sub(r"[^0-9A-Fa-f]", "", t).upper()
            if len(h) == 12 and h not in macs:
                macs.append(h)
    res = []
    for i, h in enumerate(macs[:20]):
        mac = ":".join(h[k:k + 2] for k in range(0, 12, 2)) if len(h) == 12 else ""
        oui = h[:6]
        local = bool(int(h[1], 16) & 2)
        r = {"mac": mac, "oui": ":".join(oui[k:k + 2] for k in range(0, 6, 2)), "local": local, "multicast": bool(int(h[1], 16) & 1)}
        if local:
            r["fabricante"] = ""
            r["obs"] = "Endereço administrado localmente (MAC aleatório ou virtual): não tem fabricante registrado."
        elif oui in _oui_cache:
            r["fabricante"] = _oui_cache[oui]
        else:
            if i:
                time.sleep(1.1)  # o serviço gratuito aceita cerca de 1 consulta por segundo
            try:
                with saida_abrir(urllib.request.Request(f"https://api.macvendors.com/{oui}", headers={"User-Agent": "Phantom-Ferramentas/1.0"}), 10) as rr:
                    r["fabricante"] = _oui_cache[oui] = rr.read(300).decode("utf-8", "replace").strip()
            except urllib.error.HTTPError as ex:
                if ex.code == 404:
                    r["fabricante"] = _oui_cache[oui] = ""
                    r["obs"] = "Prefixo não encontrado na base da IEEE."
                else:
                    r["erro"] = f"Serviço de consulta respondeu HTTP {ex.code}."
            except Exception as ex:  # noqa: BLE001
                r["erro"] = erro_saida(ex, "api.macvendors.com")
        res.append(r)
    return {"macs": res, "ignorados": max(0, len(macs) - 20)}


async def ferr_util_api(req):
    """POST {ferramenta, ...}: ferramentas de consulta rápida (respondem na hora)."""
    b = await corpo(req)
    f = b.get("ferramenta")
    try:
        if f == "http":
            metodo = "HEAD" if b.get("metodo") == "HEAD" else "GET"
            r = {"saltos": await run_in_threadpool(ferr_http, str(b.get("url") or ""), metodo, bool(b.get("ignorar_cert")))}
            alvo = str(b.get("url") or "")[:200]
        elif f == "curl":
            metodo = str(b.get("metodo") or "GET").upper()
            if metodo not in ("GET", "HEAD", "OPTIONS", "POST", "PUT", "PATCH", "DELETE"):
                raise ValueError("Método inválido.")
            if metodo in ("POST", "PUT", "PATCH", "DELETE") and (m := exigir_operador(req)):
                return erro(f"{m} Os métodos POST, PUT, PATCH e DELETE exigem perfil de operador.", 403)
            cabs = []
            for ln in str(b.get("cabecalhos") or "").splitlines()[:50]:
                if not ln.strip():
                    continue
                k, sep, v = ln.partition(":")
                k, v = k.strip(), v.strip()
                if not sep or not re.fullmatch(r"[!#$%&'*+.^_`|~0-9A-Za-z-]{1,100}", k) or re.search(r"[\r\n\x00]", v) or len(v) > 8000:
                    raise ValueError(f"Cabeçalho inválido: {ln.strip()[:80]}. Use o formato Nome: valor, um por linha.")
                cabs.append((k, v))
            corpo_txt = b.get("corpo")
            corpo_b = str(corpo_txt).encode() if corpo_txt not in (None, "") else None
            if corpo_b and len(corpo_b) > 1024 * 1024:
                raise ValueError("Corpo maior que 1 MB.")
            if corpo_b and metodo in ("GET", "HEAD"):
                raise ValueError("Para enviar corpo, use POST, PUT, PATCH ou DELETE.")
            try:
                timeout = max(1, min(60, int(b.get("timeout") or 15)))
            except ValueError:
                raise ValueError("Timeout inválido.") from None
            ip_fixo = ferr_alvo(b["ip"]) if str(b.get("ip") or "").strip() else ""
            if ip_fixo and not re.fullmatch(r"[0-9a-f.:]+", ip_fixo):
                raise ValueError("Em Resolver para, informe um IP.")
            r = {"saltos": await run_in_threadpool(ferr_http, str(b.get("url") or ""), metodo, bool(b.get("ignorar_cert")), cabs, corpo_b,
                                                   bool(b.get("seguir", True)), timeout, ip_fixo, True)}
            alvo = f"{metodo} {str(b.get('url') or '')[:200]}" + (f" via {ip_fixo}" if ip_fixo else "")
        elif f in ("cert", "banner"):
            host, porta = ferr_alvo(b.get("host")), int(b.get("porta") or (443 if f == "cert" else 25))
            if not 1 <= porta <= 65535:
                raise ValueError("Porta inválida: use um número de 1 a 65535.")
            r = await run_in_threadpool(ferr_cert, host, porta, ferr_alvo(b["sni"]) if b.get("sni") else "") if f == "cert" else await run_in_threadpool(ferr_banner, host, porta)
            alvo = f"{host}:{porta}"
        elif f == "ntp":
            alvo = ferr_alvo(b.get("servidor") or "")
            r = await run_in_threadpool(ferr_ntp, alvo)
        elif f == "propagacao":
            tipo = str(b.get("tipo") or "A").upper()
            if tipo not in DNS_TIPOS:
                raise ValueError("Tipo de registro inválido.")
            alvo = ferr_alvo(b.get("nome"))
            r = await run_in_threadpool(ferr_propagacao, alvo, tipo)
            alvo += " " + tipo
        elif f == "ip_publico":
            alvo, r = "", await run_in_threadpool(ferr_ip_publico)
        elif f == "mac":
            r = await run_in_threadpool(ferr_mac, str(b.get("texto") or "")[:5000])
            if not r["macs"]:
                raise ValueError("Nenhum endereço MAC reconhecido. Exemplos: 00:1A:2B:3C:4D:5E, 001a.2b3c.4d5e ou 00-1A-2B-3C-4D-5E.")
            alvo = ", ".join(m["mac"] for m in r["macs"])[:200]
        elif f == "snmp":
            host, porta = ferr_alvo(b.get("host")), int(b.get("porta") or 161)
            versao = str(b.get("versao") or "2c")
            if versao not in ("1", "2c", "3") or not 1 <= porta <= 65535:
                raise ValueError("Versão ou porta inválida.")
            auth, priv = str(b.get("auth") or "none"), str(b.get("priv") or "none")
            if auth not in ("none", "md5", "sha") or priv not in ("none", "aes") or (priv != "none" and auth == "none"):
                raise ValueError("Combinação de segurança inválida: privacidade exige autenticação.")
            oid = str(b.get("oid") or "").strip().lstrip(".")
            if oid and not re.fullmatch(r"\d+(\.\d+)+", oid):
                raise ValueError("OID inválido. Exemplo: 1.3.6.1.2.1.1.5.0")
            r = await run_in_threadpool(ferr_snmp, host, porta, versao, str(b.get("community") or "public"), str(b.get("usuario") or ""), auth,
                                        str(b.get("auth_senha") or ""), priv, str(b.get("priv_senha") or ""), oid, bool(b.get("interfaces")))
            alvo = f"{host}:{porta} SNMPv{versao}"
        elif f == "syslog":
            host, porta = ferr_alvo(b.get("host")), int(b.get("porta") or 514)
            proto, formato = str(b.get("proto") or "udp"), str(b.get("formato") or "5424")
            fac, sev = str(b.get("facility") or "local7"), str(b.get("sev") or "info")
            if proto not in ("udp", "tcp", "tls") or formato not in ("5424", "3164") or fac not in SYSLOG_FAC or sev not in SYSLOG_SEV or not 1 <= porta <= 65535:
                raise ValueError("Parâmetros inválidos.")
            texto = re.sub(r"[\r\n]+", " ", str(b.get("texto") or "Mensagem de teste do Phantom"))[:300]
            r = await run_in_threadpool(ferr_syslog_teste, host, porta, proto, formato, fac, sev, texto, bool(b.get("ignorar_cert")), req.state.usuario["usuario"])
            alvo = f"{host}:{porta}/{proto}"
        elif f == "tls":
            host, porta = ferr_alvo(b.get("host")), int(b.get("porta") or 443)
            if not 1 <= porta <= 65535:
                raise ValueError("Porta inválida: use um número de 1 a 65535.")
            r = await run_in_threadpool(ferr_tls, host, porta, ferr_alvo(b["sni"]) if b.get("sni") else "")
            alvo = f"{host}:{porta}"
        else:
            return erro("Ferramenta inválida.")
    except ValueError as ex:
        return erro(str(ex))
    except (TimeoutError, OSError) as ex:
        return erro((str(ex) or "Sem resposta (tempo esgotado).") if isinstance(ex, TimeoutError) else f"Falha: {getattr(ex, 'strerror', None) or ex}")
    auditar(req, "ferramentas", {"http": "testou HTTP", "curl": "executou cURL", "cert": "consultou certificado", "banner": "leu banner", "ntp": "consultou NTP", "propagacao": "consultou propagação DNS",
                                 "ip_publico": "consultou o IP público", "mac": "consultou fabricante de MAC", "snmp": "testou SNMP", "syslog": "enviou syslog de teste",
                                 "tls": "testou TLS"}[f], alvo)
    return j({"ok": True, **r})


# --- consulta DNS (cliente próprio, sem biblioteca extra)
DNS_TIPOS = {"A": 1, "NS": 2, "CNAME": 5, "SOA": 6, "PTR": 12, "MX": 15, "TXT": 16, "AAAA": 28, "SRV": 33, "CAA": 257}
DNS_RCODE = {0: "NOERROR", 1: "FORMERR", 2: "SERVFAIL", 3: "NXDOMAIN", 4: "NOTIMP", 5: "REFUSED"}
_dns_sis = {"t": 0, "v": []}


def dns_servidores_sistema():
    """Servidores DNS configurados no sistema operacional do Phantom (guardado por 10 min)."""
    if time.time() - _dns_sis["t"] < 600:
        return _dns_sis["v"]
    v = []
    try:
        if os.name == "nt":
            import subprocess
            out = subprocess.run(["powershell", "-NoProfile", "-Command",
                                  "Get-DnsClientServerAddress -AddressFamily IPv4 | Where-Object {$_.ServerAddresses} | ForEach-Object {$_.ServerAddresses}"],
                                 capture_output=True, timeout=15, creationflags=0x08000000).stdout.decode("oem", "replace")
            v = [x.strip() for x in out.split() if re.fullmatch(r"\d+\.\d+\.\d+\.\d+", x.strip())]
        else:
            with open("/etc/resolv.conf", encoding="utf-8") as f:
                v = [ln.split()[1] for ln in f if ln.startswith("nameserver") and len(ln.split()) > 1]
    except Exception:  # noqa: BLE001
        v = []
    _dns_sis.update({"t": time.time(), "v": list(dict.fromkeys(v))[:4]})
    return _dns_sis["v"]


def _dns_nome(buf, i):
    partes, pulou, fim = [], False, i
    for _ in range(128):
        n = buf[i]
        if n == 0:
            i += 1
            break
        if n & 0xC0 == 0xC0:
            if not pulou:
                fim = i + 2
            i, pulou = ((n & 0x3F) << 8) | buf[i + 1], True
            continue
        partes.append(buf[i + 1:i + 1 + n].decode("latin-1"))
        i += 1 + n
    return ".".join(partes) + ".", (fim if pulou else i)


def dns_consultar(nome, tipo, servidor, timeout=4.0):
    import ipaddress
    import socket
    import struct
    q = DNS_TIPOS[tipo]
    if tipo == "PTR":
        try:
            nome = ipaddress.ip_address(nome).reverse_pointer
        except ValueError:
            pass
    tid = secrets.randbits(16)
    pkt = struct.pack(">HHHHHH", tid, 0x0100, 1, 0, 0, 0) + b"".join(bytes([len(p)]) + p.encode("idna") for p in nome.strip(".").split(".") if p) + b"\0" + struct.pack(">HH", q, 1)
    t0 = time.time()
    fam = socket.AF_INET6 if ":" in servidor else socket.AF_INET
    with socket.socket(fam, socket.SOCK_DGRAM) as s:
        s.settimeout(timeout)
        s.sendto(pkt, (servidor, 53))
        while True:
            buf, _ = s.recvfrom(65535)
            if len(buf) >= 12 and struct.unpack(">H", buf[:2])[0] == tid:
                break
    if struct.unpack(">H", buf[2:4])[0] & 0x0200:  # truncada: repete por TCP
        with socket.create_connection((servidor, 53), timeout=timeout) as s:
            s.sendall(struct.pack(">H", len(pkt)) + pkt)
            ln = struct.unpack(">H", s.recv(2))[0]
            buf = b""
            while len(buf) < ln:
                parte = s.recv(ln - len(buf))
                if not parte:
                    break
                buf += parte
    ms = round((time.time() - t0) * 1000, 1)
    _, flags, qd, an, ns, ar = struct.unpack(">HHHHHH", buf[:12])
    i = 12
    for _ in range(qd):
        _, i = _dns_nome(buf, i)
        i += 4
    inv = {v: k for k, v in DNS_TIPOS.items()}
    secoes = []
    for sec, n in (("resposta", an), ("autoridade", ns)):
        for _ in range(n):
            rn, i = _dns_nome(buf, i)
            rt, _, ttl, rl = struct.unpack(">HHIH", buf[i:i + 10])
            i += 10
            d, ini = buf[i:i + rl], i
            i += rl
            try:
                if rt == 1:
                    val = socket.inet_ntop(socket.AF_INET, d)
                elif rt == 28:
                    val = socket.inet_ntop(socket.AF_INET6, d)
                elif rt in (2, 5, 12):
                    val = _dns_nome(buf, ini)[0]
                elif rt == 15:
                    val = f"{struct.unpack('>H', d[:2])[0]} {_dns_nome(buf, ini + 2)[0]}"
                elif rt == 16:
                    k, txt = 0, []
                    while k < len(d):
                        txt.append(d[k + 1:k + 1 + d[k]].decode("utf-8", "replace"))
                        k += 1 + d[k]
                    val = "".join(txt)
                elif rt == 33:
                    pr, pe, po = struct.unpack(">HHH", d[:6])
                    val = f"{pr} {pe} {po} {_dns_nome(buf, ini + 6)[0]}"
                elif rt == 6:
                    mn, k = _dns_nome(buf, ini)
                    rn2, k = _dns_nome(buf, k)
                    ser, ref, ret, exp, mi = struct.unpack(">IIIII", buf[k:k + 20])
                    val = f"{mn} {rn2} serial {ser} refresh {ref} retry {ret} expire {exp} minimum {mi}"
                elif rt == 257:
                    tl = d[1]
                    val = f"{d[0]} {d[2:2 + tl].decode('latin-1')} \"{d[2 + tl:].decode('utf-8', 'replace')}\""
                else:
                    val = d.hex()
            except Exception:  # noqa: BLE001
                val = d.hex()
            secoes.append({"secao": sec, "nome": rn, "tipo": inv.get(rt, str(rt)), "ttl": ttl, "valor": val})
    return {"rcode": DNS_RCODE.get(flags & 0xF, str(flags & 0xF)), "autoritativa": bool(flags & 0x0400), "ms": ms, "consulta": nome, "registros": secoes}


async def ferr_dns_api(req):
    if req.method == "GET":
        with closing(conectar()) as c:
            cad = [{"nome": r["nome"], "host": r["host"]} for r in c.execute("SELECT nome, host FROM dns_servidores ORDER BY nome")]
        return j({"ok": True, "sistema": await run_in_threadpool(dns_servidores_sistema), "cadastrados": cad, "tipos": list(DNS_TIPOS)})
    b = await corpo(req)
    tipo = str(b.get("tipo") or "A").upper()
    if tipo not in DNS_TIPOS:
        return erro("Tipo de registro inválido.")
    try:
        nome = ferr_alvo(b.get("nome"))
        servidor = ferr_alvo(b.get("servidor") or (await run_in_threadpool(dns_servidores_sistema) or [""])[0])
    except ValueError as ex:
        return erro(str(ex))
    if not re.fullmatch(r"[\d.]+|[0-9a-f:]+", servidor):
        import socket
        try:
            servidor = (await run_in_threadpool(socket.gethostbyname, servidor))
        except OSError:
            return erro(f"Não consegui resolver o nome do servidor DNS {servidor}.")
    try:
        r = await run_in_threadpool(dns_consultar, nome, tipo, servidor)
    except TimeoutError:
        return erro(f"O servidor {servidor} não respondeu (sem resposta em 4 segundos na porta 53).")
    except OSError as ex:
        return erro(f"Falha ao consultar {servidor}: {ex}")
    auditar(req, "ferramentas", "consultou DNS", f"{nome} {tipo} @{servidor}")
    return j({"ok": True, "servidor": servidor, "tipo": tipo, **r})


# --- whois por RDAP (HTTPS)
def _rdap_vcard(ent):
    for item in (ent.get("vcardArray") or [None, []])[1]:
        if item and item[0] == "fn" and item[3]:
            return str(item[3])
    return ent.get("handle") or ""


def ferr_rdap(q):
    import ipaddress
    import urllib.error
    import urllib.request
    q = q.strip()
    m = re.fullmatch(r"(?i)(?:AS)?(\d{1,10})", q)
    try:
        ipaddress.ip_network(q, strict=False)
        tipo, cam = "ip", "ip/" + q
    except ValueError:
        if m:
            tipo, cam = "asn", "autnum/" + m.group(1)
        else:
            tipo, cam = "dominio", "domain/" + ferr_alvo(q)
    base = (cfg().get("ferr_rdap_url") or CFG_PADRAO["ferr_rdap_url"]).rstrip("/")
    req = urllib.request.Request(f"{base}/{cam}", headers={"Accept": "application/rdap+json, application/json", "User-Agent": "Phantom-Ferramentas/1.0"})
    try:
        with saida_abrir(req, 25) as r:
            final = r.geturl()
            d = json.loads(r.read(3 * 1024 * 1024).decode("utf-8", "replace"))
    except urllib.error.HTTPError as ex:
        if ex.code == 404:
            raise RuntimeError("Nada encontrado no RDAP para essa consulta (domínio não registrado ou sem servidor RDAP).") from None
        raise RuntimeError(f"O RDAP respondeu HTTP {ex.code}.") from None
    ev = {e.get("eventAction"): (e.get("eventDate") or "")[:19].replace("T", " ") for e in d.get("events") or []}
    ents = []
    for e in d.get("entities") or []:
        ents.append({"papeis": ", ".join(e.get("roles") or []), "nome": _rdap_vcard(e), "handle": e.get("handle") or ""})
    res = {"tipo": tipo, "consulta": q, "servidor": final.split("/")[2] if final else "", "handle": d.get("handle") or "",
           "nome": d.get("ldhName") or d.get("name") or "", "status": d.get("status") or [], "eventos": ev, "entidades": ents[:12],
           "nameservers": [n.get("ldhName", "").lower() for n in d.get("nameservers") or []],
           "inicio": d.get("startAddress") or "", "fim": d.get("endAddress") or "", "pais": d.get("country") or "",
           "dnssec": (d.get("secureDNS") or {}).get("delegationSigned"), "bruto": d}
    return res


async def ferr_whois_api(req):
    q = str((await corpo(req)).get("consulta") or "").strip()
    if not q:
        return erro("Informe um domínio, IP, prefixo ou ASN.")
    try:
        r = await run_in_threadpool(ferr_rdap, q)
    except (ValueError, RuntimeError) as ex:
        return erro(str(ex))
    except Exception as ex:  # noqa: BLE001
        return erro(erro_saida(ex, "rdap.org"))
    auditar(req, "ferramentas", "consultou whois", q)
    return j({"ok": True, **r})


# ---------------------------------------------------------------- Domínios (Registro.br, GoDaddy e Namecheap)
DOM_PROVEDORES = {"registrobr": "Registro.br", "godaddy": "GoDaddy", "namecheap": "Namecheap"}
_dom_estado = {"ok": None, "quando": "", "erro": ""}
_dom_coleta = {"rodando": False, "feitos": 0, "total": 0, "quem": "", "inicio": ""}  # rodada em andamento, vista por todos
_dom_coleta_lock = threading.Lock()
_dom_agora = threading.Event()


def dom_tabela():
    with _db_lock, closing(conectar()) as c, c:
        c.execute("CREATE TABLE IF NOT EXISTS dominios(id INTEGER PRIMARY KEY, dominio TEXT NOT NULL, provedor TEXT NOT NULL, criado TEXT, criado_por TEXT, "
                  "status TEXT DEFAULT 'pendente', status_desc TEXT DEFAULT 'Aguardando consulta', expira TEXT, publicacao TEXT, nameservers TEXT, "
                  "verificado TEXT, erro TEXT, UNIQUE(dominio, provedor))")
        cols = {r[1] for r in c.execute("PRAGMA table_info(dominios)")}
        for col, tipo in (("situacao", "TEXT DEFAULT 'Ativo'"), ("auto_renew", "TEXT"), ("notas", "TEXT"), ("owner", "TEXT"), ("conta", "TEXT"),
                          ("moeda", "TEXT"), ("preco", "REAL")):
            if col not in cols:
                c.execute(f"ALTER TABLE dominios ADD COLUMN {col} {tipo}")


DOM_META = ("situacao", "auto_renew", "notas", "owner", "conta", "moeda", "preco")  # campos informados por quem cadastra (não vêm da consulta)


def _dom_txt(v):
    v = str(v if v is not None else "").strip()
    return "" if v.lower() in ("none", "null", "nan", "-") else v[:300]


def dom_sim_nao(v):
    v = _dom_txt(v).lower()
    return "Sim" if v in ("sim", "s", "yes", "y", "true", "1", "on") else "Não" if v in ("não", "nao", "n", "no", "false", "0", "off") else ""


def dom_preco(txt, moeda=""):
    """'BRL - 89.99', 'BRL - 20,607.88', 'R$ 89,99', '10.5' -> (moeda, valor ou None)."""
    t = _dom_txt(txt)
    u = t.upper()
    m = re.search(r"\b(BRL|USD|EUR)\b", u)
    moeda = m.group(1) if m else "BRL" if "R$" in u else "USD" if "$" in u else _dom_txt(moeda).upper()[:3]
    n = re.sub(r"[^0-9.,]", "", re.sub(r"^\s*[A-Za-z$]+\$?\s*-\s*", "", t))
    if not n:
        return moeda, None
    if "," in n and "." in n:
        n = n.replace(",", "") if n.rfind(".") > n.rfind(",") else n.replace(".", "").replace(",", ".")
    elif "," in n:
        n = n.replace(",", ".") if len(n.rsplit(",", 1)[1]) <= 2 else n.replace(",", "")
    try:
        return moeda, round(float(n), 2)
    except ValueError:
        return moeda, None


def dom_meta(b, base=None):
    """Normaliza os campos informados. Com base, só sobrescreve o que veio preenchido (para a importação não apagar dados)."""
    out = dict(base or {})
    if "situacao" in b and _dom_txt(b["situacao"]):
        out["situacao"] = _dom_txt(b["situacao"])[:40]
    if "auto_renew" in b and (dom_sim_nao(b["auto_renew"]) or base is None):
        out["auto_renew"] = dom_sim_nao(b["auto_renew"])
    for k in ("notas", "owner", "conta"):
        if k in b and (_dom_txt(b[k]) or base is None):
            out[k] = _dom_txt(b[k])
    if "preco" in b or "moeda" in b:
        moeda, valor = dom_preco(b.get("preco", ""), b.get("moeda", ""))
        if valor is not None or base is None:
            out["preco"] = valor
            out["moeda"] = moeda or ("BRL" if valor is not None else "")
    return out


def dom_normalizar(dominio, provedor):
    d = str(dominio or "").strip().lower().rstrip(".")
    d = re.sub(r"^https?://", "", d).split("/")[0]
    p = re.sub(r"[^a-z]", "", str(provedor or "").strip().lower())
    p = {"registro": "registrobr", "registrobr": "registrobr", "br": "registrobr", "godaddy": "godaddy", "gd": "godaddy", "namecheap": "namecheap", "nc": "namecheap"}.get(p, p)
    if not re.fullmatch(r"(?=.{3,253}$)([a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?\.)+[a-z0-9-]{2,63}", d):
        raise ValueError(f"Domínio inválido: {dominio}")
    if p not in DOM_PROVEDORES:
        raise ValueError(f"Provedor inválido para {d}: use registrobr, godaddy ou namecheap.")
    return d, p


def dom_dias(expira):
    if not expira:
        return None
    try:
        t = datetime.fromisoformat(str(expira).replace("Z", "+00:00"))
        if t.tzinfo is None:
            t = t.replace(tzinfo=FUSO)
        return (t - datetime.now(t.tzinfo)).days
    except ValueError:
        return None


def _dom_get_json(url, headers=None):
    import urllib.request
    req = urllib.request.Request(url, headers={"User-Agent": "Phantom-Dominios/1.0", "Accept": "application/json", **(headers or {})})
    with saida_abrir(req, 30) as r:  # proxy só pelo HTTPS_PROXY do ambiente, como o httpx
        return json.loads(r.read(2 * 1024 * 1024).decode("utf-8", "replace"))


def dom_consultar_registrobr(dominio):
    mapa = {0: ("disponivel", "Disponível"), 1: ("indisponivel", "Indisponível"), 2: ("registrado", "Registrado"), 3: ("desconhecido", "Desconhecido")}
    base = (cfg().get("dom_registrobr_url") or CFG_PADRAO["dom_registrobr_url"]).rstrip("/")
    d = {}
    for tentativa in range(3):  # status 8 = limite de consultas do Registro.br: espera e tenta de novo
        d = _dom_get_json(f"{base}/{dominio}")
        if d.get("status") != 8:
            break
        time.sleep(2 + tentativa * 2)
    st = d.get("status")
    if st == 8:
        raise RuntimeError("Registro.br recusou por limite de consultas (status 8). Tenta de novo na próxima rodada.")
    status, desc = mapa.get(st, ("registrado", f"Registrado (código {st})") if d.get("expires-at") else ("desconhecido", f"Desconhecido ({st})"))
    return {"status": status, "status_desc": desc, "expira": d.get("expires-at") or "", "publicacao": d.get("publication-status") or "",
            "nameservers": ", ".join(d.get("hosts") or [])}


def dom_consultar_godaddy(dominio):
    k, s = os.environ.get("GODADDY_API_KEY", ""), os.environ.get("GODADDY_API_SECRET", "")
    if not (k and s):
        raise RuntimeError("Credencial da GoDaddy ausente: defina GODADDY_API_KEY e GODADDY_API_SECRET no .env.")
    import urllib.error
    base = (cfg().get("dom_godaddy_url") or CFG_PADRAO["dom_godaddy_url"]).rstrip("/")
    try:
        d = _dom_get_json(f"{base}/v1/domains/{dominio}", {"Authorization": f"sso-key {k}:{s}"})
    except urllib.error.HTTPError as ex:
        if ex.code == 404:
            raise RuntimeError("A GoDaddy não encontrou o domínio nesta conta (HTTP 404).") from None
        if ex.code in (401, 403):
            raise RuntimeError(f"A GoDaddy recusou a credencial (HTTP {ex.code}). Confira GODADDY_API_KEY e GODADDY_API_SECRET.") from None
        raise
    mapa = {"ACTIVE": ("registrado", "Registrado"), "SUSPENDED": ("indisponivel", "Suspenso"), "CANCELLED": ("indisponivel", "Cancelado"), "EXPIRED": ("indisponivel", "Expirado")}
    st = d.get("status") or ""
    status, desc = mapa.get(st, ("desconhecido", st or "Desconhecido"))
    ns = d.get("nameServers") or []
    r = {"status": status, "status_desc": desc, "expira": d.get("expires") or "", "publicacao": "", "nameservers": ", ".join(ns) if isinstance(ns, list) else ""}
    if isinstance(d.get("renewAuto"), bool):
        r["auto_renew"] = "Sim" if d["renewAuto"] else "Não"
    return r


NC_NS = "{http://api.namecheap.com/xml.response}"
NC_ERROS = {  # códigos de erro mais comuns da Namecheap, com uma explicação do que fazer
    "1011150": "IP não liberado na Namecheap: cadastre o IP público de saída do Phantom em Profile › Tools › Namecheap API Access e confira NAMECHEAP_CLIENT_IP no .env.",
    "1011102": "A Namecheap recusou a chave (NAMECHEAP_API_KEY inválida ou API desligada na conta).",
    "1011104": "A Namecheap recusou o usuário da API (NAMECHEAP_API_USER).",
    "1010101": "A Namecheap recusou o usuário da API (NAMECHEAP_API_USER).",
    "1050900": "A Namecheap não conseguiu validar o IP informado em NAMECHEAP_CLIENT_IP.",
    "500000": "Limite de chamadas da API da Namecheap atingido. A próxima rodada tenta de novo.",
}
_nc_lock = threading.Lock()
_nc_ultimo = [0.0]
_nc_lista = {"t": 0.0, "dados": {}}


def nc_credenciais():
    u = os.environ.get("NAMECHEAP_API_USER", "").strip()
    return {"user": u, "key": os.environ.get("NAMECHEAP_API_KEY", "").strip(), "username": os.environ.get("NAMECHEAP_USERNAME", "").strip() or u,
            "ip": os.environ.get("NAMECHEAP_CLIENT_IP", "").strip()}


def nc_ok():
    c = nc_credenciais()
    return bool(c["user"] and c["key"] and c["ip"])


def nc_chamar(comando, **params):
    """Uma chamada à API XML da Namecheap. Respeita o limite (50 por minuto): no máximo uma chamada a cada 1,3 s."""
    import urllib.parse
    import urllib.request
    import xml.etree.ElementTree as ET
    c = nc_credenciais()
    if not (c["user"] and c["key"] and c["ip"]):
        raise RuntimeError("Credencial da Namecheap ausente: defina NAMECHEAP_API_USER, NAMECHEAP_API_KEY e NAMECHEAP_CLIENT_IP no .env.")
    base = cfg().get("dom_namecheap_url") or CFG_PADRAO["dom_namecheap_url"]
    q = {"ApiUser": c["user"], "ApiKey": c["key"], "UserName": c["username"], "ClientIp": c["ip"], "Command": comando, **{k: str(v) for k, v in params.items()}}
    with _nc_lock:
        espera = 1.3 - (time.time() - _nc_ultimo[0])
        if espera > 0:
            time.sleep(espera)
        _nc_ultimo[0] = time.time()
    req = urllib.request.Request(base + "?" + urllib.parse.urlencode(q), headers={"User-Agent": "Phantom-Dominios/1.0", "Accept": "application/xml"})
    with saida_abrir(req, 30) as r:
        raiz = ET.fromstring(r.read(5 * 1024 * 1024))
    if (raiz.get("Status") or "").upper() != "OK":
        erros = [(e.get("Number") or "", (e.text or "").strip()) for e in raiz.iter(NC_NS + "Error")]
        num, txt = erros[0] if erros else ("", "erro sem descrição")
        raise RuntimeError(NC_ERROS.get(num) or f"Namecheap recusou a consulta ({num}): {txt[:200]}")
    return raiz


def nc_data(t):
    """'02/15/2022' (MM/DD/YYYY) -> '2022-02-15T00:00:00'."""
    try:
        return datetime.strptime(str(t or "").strip(), "%m/%d/%Y").strftime("%Y-%m-%dT00:00:00")
    except ValueError:
        return ""


def nc_lista(forcar=False):
    """Todos os domínios da conta (getList, 100 por página), guardados por 10 minutos: uma rodada inteira usa poucas chamadas."""
    if not forcar and _nc_lista["dados"] and time.time() - _nc_lista["t"] < 600:
        return _nc_lista["dados"]

    def ler():
        dados, pag = {}, 1
        while True:
            raiz = nc_chamar("namecheap.domains.getList", PageSize=100, Page=pag, SortBy="NAME")
            for d in raiz.iter(NC_NS + "Domain"):
                nome = (d.get("Name") or "").lower()
                if nome:
                    dados[nome] = {k: d.get(k) or "" for k in ("Expires", "IsExpired", "IsLocked", "AutoRenew", "IsOurDNS")}
            total = int(next((p.findtext(NC_NS + "TotalItems") for p in raiz.iter(NC_NS + "Paging")), "0") or 0)
            if pag * 100 >= total or pag >= 100:
                break
            pag += 1
        _nc_lista.update({"t": time.time(), "dados": dados})
        return dados
    return uma_vez("nc:lista", ler)


def dom_consultar_namecheap(dominio):
    d = nc_lista().get(dominio)
    if d is None:
        raise RuntimeError("A Namecheap não encontrou o domínio nesta conta.")
    expirado = d["IsExpired"].lower() == "true"
    r = {"status": "indisponivel" if expirado else "registrado", "status_desc": "Expirado" if expirado else "Registrado",
         "expira": nc_data(d["Expires"]), "publicacao": "", "nameservers": "", "auto_renew": "Sim" if d["AutoRenew"].lower() == "true" else "Não"}
    sld, _, tld = dominio.partition(".")
    try:  # nameservers: uma chamada por domínio; se falhar, o resto do resultado continua valendo
        raiz = nc_chamar("namecheap.domains.dns.getList", SLD=sld, TLD=tld)
        r["nameservers"] = ", ".join((n.text or "").strip().lower() for n in raiz.iter(NC_NS + "Nameserver") if (n.text or "").strip())
    except Exception:  # noqa: BLE001
        pass
    return r


def dom_consultar(dominio, provedor):
    """Consulta um domínio e grava o resultado. Pedidos iguais ao mesmo tempo viram uma consulta só."""
    def ler():
        try:
            r = {"registrobr": dom_consultar_registrobr, "godaddy": dom_consultar_godaddy, "namecheap": dom_consultar_namecheap}[provedor](dominio)
            r["erro"] = ""
        except Exception as ex:  # noqa: BLE001
            host = {"godaddy": "api.godaddy.com", "namecheap": "api.namecheap.com"}.get(provedor, "registro.br")
            r = {"status": "erro", "status_desc": "Erro na consulta", "erro": erro_saida(ex, host) if not isinstance(ex, RuntimeError) else str(ex)[:300]}
        r["verificado"] = agora()
        with _db_lock, closing(conectar()) as c, c:
            if r["status"] == "erro":  # erro não apaga o que já se sabia (vencimento, nameservers)
                c.execute("UPDATE dominios SET status=?, status_desc=?, erro=?, verificado=? WHERE dominio=? AND provedor=?",
                          (r["status"], r["status_desc"], r["erro"], r["verificado"], dominio, provedor))
            else:
                c.execute("UPDATE dominios SET status=?, status_desc=?, expira=?, publicacao=?, nameservers=?, erro='', verificado=? WHERE dominio=? AND provedor=?",
                          (r["status"], r["status_desc"], r["expira"], r["publicacao"], r["nameservers"], r["verificado"], dominio, provedor))
                if r.get("auto_renew"):
                    c.execute("UPDATE dominios SET auto_renew=? WHERE dominio=? AND provedor=?", (r["auto_renew"], dominio, provedor))
        return r
    return uma_vez(f"dom:{provedor}:{dominio}", ler)


def dom_coletar(quem=""):
    """Uma rodada por vez: se já houver uma em andamento (automática ou de outro usuário), não começa outra."""
    if not _dom_coleta_lock.acquire(blocking=False):
        return False
    try:
        with closing(conectar()) as c:
            itens = [dict(r) for r in c.execute("SELECT dominio, provedor FROM dominios ORDER BY provedor DESC, dominio")]
        _dom_coleta.update({"rodando": True, "feitos": 0, "total": len(itens), "quem": quem, "inicio": agora()})
        _nc_lista["t"] = 0.0  # rodada nova: lista da Namecheap lida de novo
        conf = cfg()
        lote, pausa = max(1, int(conf.get("dom_lote") or 80)), max(0.0, float(conf.get("dom_pausa_s") or 2))
        erros, n_rb = 0, 0
        for i, it in enumerate(itens):
            _dom_coleta["feitos"] = i
            if it["provedor"] == "registrobr":  # Registro.br limita consultas: uma por vez e pausa a cada lote
                if n_rb and n_rb % lote == 0:
                    time.sleep(pausa)
                n_rb += 1
            if dom_consultar(it["dominio"], it["provedor"]).get("status") == "erro":
                erros += 1
        _dom_estado.update({"ok": not erros, "quando": agora(), "erro": f"{erros} domínio(s) com erro na consulta" if erros else ""})
        batida("dominios", f"{len(itens)} domínio(s) consultado(s)" + (f", {erros} com erro" if erros else ""))
    finally:
        _dom_coleta.update({"rodando": False})
        _dom_coleta_lock.release()
    return True


DOM_DIAS_NOME = {1: "seg", 2: "ter", 3: "qua", 4: "qui", 5: "sex", 6: "sáb", 7: "dom"}


def dom_agenda(conf):
    """(dias ISO 1=segunda..7=domingo, horários HH:MM) da agenda de consulta de domínios."""
    dias = sorted({int(x) for x in str(conf.get("dom_dias") or "").split(",") if x.strip().isdigit() and 1 <= int(x) <= 7})
    horas = sorted({h.strip() for h in str(conf.get("dom_horas") or "").split(",") if re.fullmatch(r"([01]\d|2[0-3]):[0-5]\d", h.strip())})
    return dias, horas


def dom_proxima(conf, base=None):
    """Próxima execução da agenda (hora de São Paulo, sem fuso), ou None se a agenda estiver vazia."""
    dias, horas = dom_agenda(conf)
    if not dias or not horas:
        return None
    base = base or agora_sp()
    for d in range(8):
        dia = base.date() + timedelta(days=d)
        if dia.isoweekday() not in dias:
            continue
        for h in horas:
            t = datetime.combine(dia, datetime.strptime(h, "%H:%M").time())
            if t > base:
                return t
    return None


def dom_agenda_txt(conf):
    dias, horas = dom_agenda(conf)
    if dias == list(range(1, 8)):
        d = "todos os dias"
    elif len(dias) >= 3 and dias == list(range(dias[0], dias[-1] + 1)):
        d = f"{DOM_DIAS_NOME[dias[0]]} a {DOM_DIAS_NOME[dias[-1]]}"
    else:
        d = ", ".join(DOM_DIAS_NOME[x] for x in dias)
    return f"{d} às {', '.join(horas)}" if dias and horas else "agenda vazia"


def trabalhador_dominios():
    time.sleep(20)
    while True:
        intervalo = 12 * 3600
        try:
            conf = cfg()
            if conf.get("dom_modo") == "agenda":  # agenda: espera o próximo dia e horário escolhidos
                prox = dom_proxima(conf)
                espera = (prox - agora_sp()).total_seconds() if prox else 3600
                if _dom_agora.wait(max(1, min(espera, 3600))):
                    _dom_agora.clear()
                    continue  # configuração mudou: recalcula
                if not prox or agora_sp() < prox:
                    continue
                intervalo = 0
            else:
                intervalo = max(1, min(168, int(conf.get("dom_intervalo_h") or 12))) * 3600
            if conf.get("dom_ativo", "1") != "1":
                batida("dominios", "desligado")
            else:
                with closing(conectar()) as c:
                    n = c.execute("SELECT COUNT(*) FROM dominios").fetchone()[0]
                if n:
                    dom_coletar()
                else:
                    batida("dominios", "nenhum domínio cadastrado")
        except Exception as ex:  # noqa: BLE001
            batida("dominios", f"erro: {str(ex)[:150]}")
        if intervalo:
            _dom_agora.wait(intervalo)
            _dom_agora.clear()
        else:
            time.sleep(61)  # não repete a mesma execução da agenda no mesmo minuto


def dom_linhas():
    limite = int(cfg().get("dom_alerta_dias") or 20)
    with closing(conectar()) as c:
        rows = [dict(r) for r in c.execute("SELECT * FROM dominios ORDER BY dominio")]
    for r in rows:
        r["dias"] = dom_dias(r.get("expira"))
        r["a_vencer"] = r["dias"] is not None and r["dias"] < limite
    return rows, limite


async def dom_api(req):
    rows, limite = await run_in_threadpool(dom_linhas)
    conf = cfg()
    return j({"ok": True, "dominios": rows, "alerta_dias": limite, "ativo": conf.get("dom_ativo", "1") == "1",
              "intervalo_h": int(conf.get("dom_intervalo_h") or 12), "modo": conf.get("dom_modo") or "intervalo", "agenda": dom_agenda_txt(conf),
              "proxima": (p.strftime("%Y-%m-%d %H:%M") if (p := dom_proxima(conf)) else ""), "fonte": _dom_estado, "coleta": dict(_dom_coleta),
              "godaddy_ok": bool(os.environ.get("GODADDY_API_KEY") and os.environ.get("GODADDY_API_SECRET")), "namecheap_ok": nc_ok()})


async def dom_atualizar_api(req):
    if (m := exigir_operador(req)):
        return erro(m, 403)
    if not _dom_coleta["rodando"]:
        quem = req.state.usuario["usuario"] if req.state.usuario else ""
        _dom_coleta.update({"rodando": True, "feitos": 0, "total": 0, "quem": quem})  # já aparece para todos antes da thread começar
        threading.Thread(target=dom_coletar, args=(quem,), daemon=True, name="dominios-manual").start()
    return j({"ok": True, "coleta": dict(_dom_coleta)})


async def dom_coleta_api(req):
    return j({"ok": True, "coleta": dict(_dom_coleta), "fonte": _dom_estado})


def _dom_inserir(itens, quem):
    """itens: [(dominio, provedor, campos)] já normalizados. Novos entram; os que já existem só têm os campos informados atualizados."""
    novos, atualizados = [], 0
    with _db_lock, closing(conectar()) as c, c:
        for d, p, b in itens:
            r = c.execute("SELECT * FROM dominios WHERE dominio=? AND provedor=?", (d, p)).fetchone()
            if r:
                ant = {k: r[k] for k in DOM_META}
                m = dom_meta(b, ant)
                if m != ant:
                    c.execute(f"UPDATE dominios SET {', '.join(k + '=?' for k in DOM_META)} WHERE id=?", [m.get(k) for k in DOM_META] + [r["id"]])
                    atualizados += 1
                continue
            m = dom_meta(b)
            m["situacao"] = m.get("situacao") or "Ativo"
            c.execute(f"INSERT INTO dominios(dominio, provedor, criado, criado_por, {', '.join(DOM_META)}) VALUES(?,?,?,?{',?' * len(DOM_META)})",
                      [d, p, agora(), quem] + [m.get(k) for k in DOM_META])
            novos.append((d, p))
    return novos, atualizados


def _dom_consultar_bg(itens):
    if itens:
        threading.Thread(target=lambda: [dom_consultar(d, p) for d, p in itens], daemon=True, name="dominios-novos").start()


async def dom_salvar_api(req):
    """POST {dominio, provedor, id?, situacao, auto_renew, notas, owner, conta, moeda, preco}: cadastra (sem id) ou altera (com id).
    Consulta de novo só quando é novo ou mudou o domínio ou o provedor."""
    if (m := exigir_operador(req)):
        return erro(m, 403)
    b = await corpo(req)
    try:
        d, p = dom_normalizar(b.get("dominio"), b.get("provedor"))
    except ValueError as ex:
        return erro(str(ex))
    if _dom_txt(b.get("preco")) and dom_preco(b.get("preco"), b.get("moeda"))[1] is None:
        return erro("Renewal Price inválido. Use só o valor, por exemplo 89,99.")
    meta = dom_meta(b)
    meta["situacao"] = meta.get("situacao") or "Ativo"
    quem = req.state.usuario["usuario"]
    did = int(b.get("id") or 0)
    consultar = True
    with _db_lock, closing(conectar()) as c, c:
        dup = c.execute("SELECT id FROM dominios WHERE dominio=? AND provedor=?", (d, p)).fetchone()
        if dup and dup["id"] != did:
            return erro(f"{d} ({DOM_PROVEDORES[p]}) já está cadastrado.")
        sets = ", ".join(k + "=?" for k in DOM_META)
        vals = [meta.get(k) for k in DOM_META]
        if did:
            ant = c.execute("SELECT * FROM dominios WHERE id=?", (did,)).fetchone()
            if not ant:
                return erro("Domínio não encontrado.", 404)
            consultar = (ant["dominio"], ant["provedor"]) != (d, p)
            if consultar:
                c.execute(f"UPDATE dominios SET dominio=?, provedor=?, status='pendente', status_desc='Aguardando consulta', expira=NULL, publicacao=NULL, "
                          f"nameservers=NULL, verificado=NULL, erro=NULL, {sets} WHERE id=?", [d, p] + vals + [did])
            else:
                c.execute(f"UPDATE dominios SET {sets} WHERE id=?", vals + [did])
        else:
            c.execute(f"INSERT INTO dominios(dominio, provedor, criado, criado_por, {', '.join(DOM_META)}) VALUES(?,?,?,?{',?' * len(DOM_META)})", [d, p, agora(), quem] + vals)
    if did:
        auditar(req, "dominios", "alterou domínio monitorado", d, diferencas({k: ant[k] for k in ("dominio", "provedor") + DOM_META}, {"dominio": d, "provedor": p, **meta}))
    else:
        auditar(req, "dominios", "cadastrou domínio monitorado", d, {"provedor": p, **{k: v for k, v in meta.items() if v not in (None, "")}})
    r = await run_in_threadpool(dom_consultar, d, p) if consultar else None
    return j({"ok": True, "dominio": d, "provedor": p, "resultado": r})


async def dom_remover_api(req):
    if (m := exigir_operador(req)):
        return erro(m, 403)
    ids = [int(x) for x in ((await corpo(req)).get("ids") or []) if str(x).isdigit()]
    if not ids:
        return erro("Selecione pelo menos um domínio.")
    with _db_lock, closing(conectar()) as c, c:
        nomes = [r["dominio"] for r in c.execute(f"SELECT dominio FROM dominios WHERE id IN ({','.join('?' * len(ids))})", ids)]
        c.execute(f"DELETE FROM dominios WHERE id IN ({','.join('?' * len(ids))})", ids)
    auditar(req, "dominios", "removeu domínio(s) monitorado(s)", ", ".join(nomes)[:300], {"quantidade": len(nomes)})
    return j({"ok": True, "removidos": len(nomes)})


async def dom_importar_api(req):
    """POST {nome, conteudo (base64)}: planilha .xlsx com as colunas dominio e provedor, ou .txt com uma linha 'dominio|provedor'."""
    if (m := exigir_operador(req)):
        return erro(m, 403)
    b = await corpo(req)
    import base64
    try:
        bruto = base64.b64decode(b.get("conteudo") or "")
    except ValueError:
        return erro("Arquivo inválido.")
    if len(bruto) > 5 * 1024 * 1024:
        return erro("Arquivo maior que 5 MB.")
    nome = str(b.get("nome") or "").lower()
    linhas = []
    try:
        if nome.endswith(".xlsx"):
            from openpyxl import load_workbook
            ws = load_workbook(io.BytesIO(bruto), read_only=True, data_only=True).active
            it = ws.iter_rows(values_only=True)
            cab = [str(x or "").strip().lower() for x in (next(it, None) or [])]
            if "dominio" not in cab or "provedor" not in cab:
                return erro("A planilha precisa das colunas dominio e provedor na primeira linha.")
            i_d, i_p = cab.index("dominio"), cab.index("provedor")
            apel = {"status": "situacao", "situacao": "situacao", "auto_renew": "auto_renew", "auto-renew": "auto_renew", "notas": "notas", "owner": "owner",
                    "conta": "conta", "moeda": "moeda", "renewal_price": "preco", "renewal price": "preco", "preco": "preco"}
            extras = {apel[h]: i for i, h in enumerate(cab) if h in apel and not (h == "status" and "situacao" in cab)}
            for row in it:
                if row and (row[i_d] if i_d < len(row) else None):
                    linhas.append((row[i_d], row[i_p] if i_p < len(row) else "", {k: row[i] for k, i in extras.items() if i < len(row)}))
        else:
            for ln in bruto.decode("utf-8-sig", "replace").splitlines():
                ln = ln.strip()
                if ln and not ln.startswith("#"):
                    partes = [x.strip() for x in (ln.split("|") if "|" in ln else ln.split(";"))]
                    partes += [""] * (8 - len(partes))  # dominio|provedor|auto_renew|notas|owner|conta|renewal_price|status
                    linhas.append((partes[0], partes[1], {k: v for k, v in zip(("auto_renew", "notas", "owner", "conta", "preco", "situacao"), partes[2:8]) if v}))
    except Exception as ex:  # noqa: BLE001
        return erro(f"Não consegui ler o arquivo: {str(ex)[:200]}")
    validos, invalidos, vistos = [], [], set()
    for dd, pp, *resto in linhas:
        try:
            x = dom_normalizar(dd, pp)
            if x not in vistos:
                vistos.add(x)
                validos.append((*x, resto[0] if resto else {}))
        except ValueError as ex:
            invalidos.append(str(ex))
    novos, atualizados = await run_in_threadpool(_dom_inserir, validos, req.state.usuario["usuario"])
    _dom_consultar_bg(novos)
    sem_mudanca = len(validos) - len(novos) - atualizados
    auditar(req, "dominios", "importou domínios monitorados", b.get("nome", "")[:120], {"adicionados": len(novos), "atualizados": atualizados, "sem_mudanca": sem_mudanca, "invalidos": len(invalidos)})
    return j({"ok": True, "adicionados": len(novos), "atualizados": atualizados, "ja_existiam": sem_mudanca, "invalidos": invalidos[:20], "n_invalidos": len(invalidos)})


async def dom_exportar_api(req):
    from openpyxl import Workbook
    from openpyxl.styles import Font
    rows, _ = await run_in_threadpool(dom_linhas)
    wb = Workbook()
    ws = wb.active
    ws.title = "dominios"
    cab = ["dominio", "provedor", "status", "auto_renew", "notas", "owner", "conta", "moeda", "renewal_price", "situacao_consulta", "descricao", "expira_em",
           "dias_restantes", "publicacao", "nameservers", "verificado_em", "erro"]
    ws.append(cab)
    for c in ws[1]:
        c.font = Font(bold=True)
    for r in rows:
        ws.append([r["dominio"], r["provedor"], r["situacao"] or "", r["auto_renew"] or "", r["notas"] or "", r["owner"] or "", r["conta"] or "", r["moeda"] or "",
                   r["preco"], r["status"], r["status_desc"], (r["expira"] or "")[:10], r["dias"], r["publicacao"] or "", r["nameservers"] or "", r["verificado"] or "", r["erro"] or ""])
    for col, w in zip("ABCDEFGHIJKLMNOPQ", (32, 12, 10, 10, 30, 20, 28, 8, 14, 14, 22, 12, 14, 12, 60, 20, 40)):
        ws.column_dimensions[col].width = w
    out = io.BytesIO()
    wb.save(out)
    return Response(out.getvalue(), media_type="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet",
                    headers={"Content-Disposition": f'attachment; filename="dominios-{agora()[:10]}.xlsx"', "Cache-Control": "no-store"})


async def dom_config_api(req):
    chaves = ("dom_ativo", "dom_intervalo_h", "dom_alerta_dias", "dom_lote", "dom_pausa_s", "dom_modo", "dom_dias", "dom_horas")
    conf = cfg()
    if req.method == "GET":
        return j({"ok": True, "config": {k: conf.get(k, CFG_PADRAO[k]) for k in chaves},
                  "godaddy_ok": bool(os.environ.get("GODADDY_API_KEY") and os.environ.get("GODADDY_API_SECRET")), "namecheap_ok": nc_ok()})
    if (e := so_admin(req)):
        return erro(e, 403)
    b = await corpo(req)
    novos = {"dom_ativo": "1" if b.get("dom_ativo") else "0"}
    for k, lo, hi in (("dom_intervalo_h", 1, 168), ("dom_alerta_dias", 1, 365), ("dom_lote", 1, 500), ("dom_pausa_s", 0, 60)):
        try:
            v = int(str(b.get(k, conf.get(k, CFG_PADRAO[k]))).strip())
        except ValueError:
            return erro("Valores numéricos inválidos.")
        if not lo <= v <= hi:
            return erro(f"Valor fora do intervalo permitido ({lo} a {hi}).")
        novos[k] = str(v)
    modo = "agenda" if b.get("dom_modo") == "agenda" else "intervalo"
    dias, horas = dom_agenda({"dom_dias": ",".join(str(x) for x in (b.get("dom_dias") or [])), "dom_horas": ",".join(str(x) for x in (b.get("dom_horas") or []))})
    brutos = [str(x).strip() for x in (b.get("dom_horas") or []) if str(x).strip()]
    if len(horas) != len(set(brutos)):
        return erro("Horário inválido. Use o formato HH:MM, de 00:00 a 23:59.")
    if len(horas) > 24:
        return erro("Informe no máximo 24 horários.")
    if modo == "agenda" and (not dias or not horas):
        return erro("Na agenda, escolha ao menos um dia e um horário.")
    novos.update({"dom_modo": modo, "dom_dias": ",".join(map(str, dias)) or conf.get("dom_dias", CFG_PADRAO["dom_dias"]), "dom_horas": ",".join(horas) or conf.get("dom_horas", CFG_PADRAO["dom_horas"])})
    cfg_salvar(novos)
    _dom_agora.set()
    auditar(req, "dominios", "alterou a configuração de domínios", "", novos)
    return j({"ok": True})


async def dom_api_externa(req):
    """GET /api/x/dominios: lista para Grafana e outras ferramentas, com token de API (os mesmos do HUB de APIs)."""
    u = usuario_da_sessao(req.cookies.get(COOKIE))
    if not u:
        t, err, st = api_token_valido(req)
        if not t:
            return j({"ok": False, "erro": err}, st)
    rows, limite = await run_in_threadpool(dom_linhas)
    dados = [{"dominio": r["dominio"], "provedor": r["provedor"], "status": r["status"], "status_descricao": r["status_desc"], "expira_em": r["expira"] or "",
              "dias_restantes": r["dias"], "dias_restantantes": r["dias"], "a_vencer": r["a_vencer"], "publicacao": r["publicacao"] or "",
              "nameservers": r["nameservers"] or "", "verificado_em": r["verificado"] or "", "erro": r["erro"] or "", "status_dominio": r["situacao"] or "",
              "auto_renew": r["auto_renew"] or "", "notas": r["notas"] or "", "owner": r["owner"] or "", "conta": r["conta"] or "", "moeda": r["moeda"] or "",
              "preco": r["preco"], "renewal_price": f"{r['moeda']} - {r['preco']:.2f}" if r["preco"] is not None else ""} for r in rows]
    return j({"ok": True, "total_dominios": len(dados), "alerta_dias": limite, "dados": dados})


def lg_tabelas():
    with _db_lock, closing(conectar()) as c, c:
        c.execute("CREATE TABLE IF NOT EXISTS lg_estado(chave TEXT PRIMARY KEY, dados TEXT NOT NULL, quando TEXT NOT NULL)")
        c.execute("CREATE TABLE IF NOT EXISTS lg_nomes(asn INTEGER PRIMARY KEY, nome TEXT, quando TEXT)")


LG_RX_IP = r"[0-9a-fA-F:.]+(?:/\d{1,3})?"


def lg_lista_objs(conf=None):
    """Itens monitorados: uma linha por item, "AS266480 XP Investimentos" ou "170.82.68.10 Site SPCT" (IP ou prefixo)."""
    out, vistos = [], set()
    for ln in ((conf or cfg()).get("lg_asns") or "").splitlines():
        partes = ln.strip().split(None, 1)
        if not partes:
            continue
        obj, rot = partes[0], (partes[1].strip()[:60] if len(partes) > 1 else "")
        m = re.fullmatch(r"(?i)(?:AS)?(\d{1,10})", obj)
        if m:
            chave, item = f"AS{int(m.group(1))}", {"tipo": "asn", "id": int(m.group(1))}
        elif re.fullmatch(LG_RX_IP, obj) and ("." in obj or ":" in obj):
            chave, item = f"P:{obj}", {"tipo": "prefixo", "id": obj}
        else:
            continue
        if chave not in vistos:
            vistos.add(chave)
            out.append({**item, "chave": chave, "rotulo": rot})
    return out


def lg_lista_asns(conf=None):
    return [(o["id"], o["rotulo"]) for o in lg_lista_objs(conf) if o["tipo"] == "asn"]


def _lg_lista_asns_antigo(conf=None):
    """Linhas "266480 XP" ou "AS266480 XP" -> [(266480, "XP")]."""
    out, vistos = [], set()
    for ln in ((conf or cfg()).get("lg_asns") or "").splitlines():
        m = re.match(r"^\s*(?:AS)?(\d{1,10})\b\s*(.*)$", ln.strip(), re.I)
        if m and int(m.group(1)) not in vistos:
            vistos.add(int(m.group(1)))
            out.append((int(m.group(1)), m.group(2).strip()[:60]))
    return out


def _lg_get(chamada, **params):
    import urllib.parse
    import urllib.request
    base = (cfg().get("lg_url") or "https://stat.ripe.net").rstrip("/")
    params["sourceapp"] = "phantom"
    url = f"{base}/data/{chamada}/data.json?" + urllib.parse.urlencode(params)
    req = urllib.request.Request(url, headers={"User-Agent": "Phantom-LookingGlass/1.0", "Accept": "application/json"})
    with saida_abrir(req, 30) as r:  # proxy só pelo HTTPS_PROXY do ambiente, como o httpx
        d = json.loads(r.read(20 * 1024 * 1024).decode("utf-8", "replace"))
    _lg_estado["chamadas"] += 1
    if d.get("status") not in (None, "ok"):
        raise RuntimeError(f"{chamada}: {d.get('status')} {d.get('messages') or ''}"[:200])
    return d.get("data") or {}


def lg_nome(asn):
    """Nome do AS (holder), com cache em memória e no banco."""
    asn = int(asn)
    if asn in _lg_nomes_mem:
        return _lg_nomes_mem[asn]
    with closing(conectar()) as c:
        r = c.execute("SELECT nome FROM lg_nomes WHERE asn=?", (asn,)).fetchone()
    if r and r["nome"]:
        _lg_nomes_mem[asn] = r["nome"]
        return r["nome"]
    try:
        nome = (_lg_get("as-overview", resource=f"AS{asn}").get("holder") or "").strip()
    except Exception:  # noqa: BLE001
        return ""
    nome = re.sub(rf"^AS{asn}\s*-\s*", "", nome)
    _lg_nomes_mem[asn] = nome
    with _db_lock, closing(conectar()) as c, c:
        c.execute("INSERT OR REPLACE INTO lg_nomes(asn, nome, quando) VALUES(?,?,?)", (asn, nome, agora()))
    return nome


def _lg_visib(v, fam):
    x = (v or {}).get(fam) or {}
    return [int(x.get("ris_peers_seeing") or 0), int(x.get("total_ris_peers") or 0)]


def _lg_dt(v):
    try:
        return datetime.fromisoformat(v.replace("Z", "")).replace(tzinfo=timezone.utc).astimezone(FUSO).strftime("%Y-%m-%d %H:%M:%S")
    except (AttributeError, ValueError):
        return ""


def lg_prefixo(prefixo, asn_esperado=None):
    """Origem, mais específicos, RPKI, visibilidade e caminhos (looking-glass) de um prefixo."""
    po = _lg_get("prefix-overview", resource=prefixo)
    pfx = po.get("resource") or prefixo
    origens = [{"asn": int(a["asn"]), "nome": re.sub(r"^AS\d+\s*-\s*", "", a.get("holder") or "")} for a in po.get("asns") or []]
    fam = "v6" if ":" in pfx else "v4"
    rs = _lg_get("routing-status", resource=pfx)
    asn_ref = asn_esperado or (origens[0]["asn"] if origens else None)
    rpki, roas = "", []
    if asn_ref:
        try:
            rp = _lg_get("rpki-validation", resource=f"AS{asn_ref}", prefix=pfx)
            rpki = rp.get("status") or ""
            roas = [{"origem": x.get("origin"), "prefixo": x.get("prefix"), "max": x.get("max_length")} for x in rp.get("validating_roas") or []][:10]
        except Exception:  # noqa: BLE001
            rpki = "?"
    caminhos, por_up, coletores = [], {}, set()
    try:
        lg = _lg_get("looking-glass", resource=pfx)
        for rrc in lg.get("rrcs") or []:
            for p in rrc.get("peers") or []:
                path = [x for x in (p.get("as_path") or "").split() if x.isdigit()]
                # remove prepends repetidos para achar o upstream (AS antes da origem)
                limpo = [a for i, a in enumerate(path) if i == 0 or a != path[i - 1]]
                up = int(limpo[-2]) if len(limpo) >= 2 else None
                if up:
                    por_up[up] = por_up.get(up, 0) + 1
                coletores.add(rrc.get("rrc"))
                caminhos.append({"rrc": rrc.get("rrc"), "local": rrc.get("location") or "", "path": " ".join(path), "up": up,
                                 "atualizado": _lg_dt(p.get("last_updated") or "")})
    except Exception:  # noqa: BLE001
        pass
    mais_esp = []  # blocos mais específicos dentro do prefixo, com a origem de cada um (routing-status)
    for r in rs.get("more_specifics") or []:
        if isinstance(r, dict) and r.get("prefix"):
            mais_esp.append({"prefixo": r["prefix"], "origem": r.get("origin"), "nome": ""})
    return {"prefixo": pfx, "familia": fam, "anunciado": bool(po.get("announced")), "origens": origens, "rpki": rpki, "roas": roas,
            "visib": _lg_visib(rs.get("visibility"), fam), "primeira": (rs.get("first_seen") or {}).get("time", ""),
            "mais_especificos": mais_esp[:20], "por_upstream": por_up, "coletores": len(coletores), "caminhos": caminhos[:600],
            "nomes": {str(a): lg_nome(a) for a in sorted(por_up, key=lambda k: -por_up[k])[:8]}}


LG_GRAFO_MAX = {1: 8, 2: 14, 3: 10}


def _lg_limpa_path(path, origem):
    """Remove prepends e o peer do coletor; devolve o caminho a partir da origem (origem primeiro) ou None."""
    bruto = path.split() if isinstance(path, str) else [str(x) for x in path]
    p = [a for i, a in enumerate(bruto) if i == 0 or a != bruto[i - 1]]
    if not p or p[-1] != str(origem):
        return None
    p = p[1:] if len(p) > 2 else p  # o primeiro AS é o peer do coletor (quem observa), não um trânsito
    return list(reversed(p))


def _lg_contar(paths, origem):
    """paths: iterável de AS paths. Devolve (nivel, peso_no, arestas) até 3 saltos a partir da origem."""
    arestas, peso, nivel = {}, {}, {str(origem): 0}
    for path in paths:
        inv = _lg_limpa_path(path, origem)
        if not inv:
            continue
        inv = inv[:4]
        for i, a in enumerate(inv):
            nivel[a] = min(nivel.get(a, 9), i)
            peso[a] = peso.get(a, 0) + 1
            if i:
                arestas[(inv[i - 1], a)] = arestas.get((inv[i - 1], a), 0) + 1
    return nivel, peso, arestas


def _lg_montar(origem, familia, agora_c, antes_c=None, total=0):
    nv, pa, aa = agora_c
    nv2, pb, ab = antes_c or ({}, {}, {})
    nivel = dict(nv2)
    for a, lv in nv.items():
        nivel[a] = min(nivel.get(a, 9), lv)
    peso = {a: max(pa.get(a, 0), pb.get(a, 0)) for a in set(pa) | set(pb)}
    if len(peso) <= 1:
        return None
    manter = {str(origem)}
    for n in (1, 2, 3):
        cand = sorted((a for a, lv in nivel.items() if lv == n), key=lambda a: -peso.get(a, 0))
        manter |= set(cand[:LG_GRAFO_MAX[n]])
    chaves = [k for k in set(aa) | set(ab) if k[0] in manter and k[1] in manter and nivel.get(k[1]) == nivel.get(k[0], 9) + 1]
    ars = [[a, b, aa.get((a, b), 0)] + ([ab.get((a, b), 0)] if antes_c else []) for a, b in chaves]
    usados = {str(origem)} | {x for e in ars for x in e[:2]}
    nos = [{"asn": int(a), "nome": lg_nome(a), "nivel": nivel[a], "peso": pa.get(a, 0), **({"peso_antes": pb.get(a, 0)} if antes_c else {})} for a in usados]
    return {"familia": familia, "nos": sorted(nos, key=lambda x: (x["nivel"], -max(x["peso"], x.get("peso_antes", 0)))),
            "arestas": sorted(ars, key=lambda e: -max(e[2:])), "caminhos": total}


def lg_grafo(prefixos, origem, familia="v4"):
    """Propagação da rota (estilo bgp.he.net): caminhos lidos a partir da origem, até 3 saltos, com o peso de cada ligação."""
    paths = [c["path"] for p in prefixos if not p.get("erro") and p.get("familia", "v4") == familia for c in p.get("caminhos") or []]
    return _lg_montar(origem, familia, _lg_contar(paths, origem), total=len(paths))


def lg_adjacencias(prefixos, origem):
    """Ligações AS->AS depois do upstream (upstream->trânsito e trânsito->trânsito), com a quantidade de caminhos e os prefixos."""
    out = {}
    for p in prefixos or []:
        if p.get("erro"):
            continue
        for c in p.get("caminhos") or []:
            inv = _lg_limpa_path(c["path"], origem)
            for i in range(1, min(len(inv or []), 4) - 1 if inv else 0):
                k = (inv[i], inv[i + 1])
                x = out.setdefault(k, [0, set()])
                x[0] += 1
                x[1].add(p["prefixo"])
    return out


LG_MAX_PFX = 40
LG_ADJ_MIN = 5


def lg_asn(asn, rotulo="", max_pfx=None):
    asn = int(asn)
    ov = _lg_get("as-overview", resource=f"AS{asn}")
    rs = _lg_get("routing-status", resource=f"AS{asn}")
    ap = _lg_get("announced-prefixes", resource=f"AS{asn}")
    nb = _lg_get("asn-neighbours", resource=f"AS{asn}")
    holder = re.sub(rf"^AS{asn}\s*-\s*", "", ov.get("holder") or "")
    if holder:
        _lg_nomes_mem[asn] = holder
    ups = []
    for n in nb.get("neighbours") or []:
        if n.get("type") == "left":
            ups.append({"asn": int(n["asn"]), "nome": lg_nome(n["asn"]), "power": n.get("power", 0), "v4": n.get("v4_peers", 0), "v6": n.get("v6_peers", 0)})
    ups.sort(key=lambda x: -(x["power"] or 0))
    prefixos, todos = [], ap.get("prefixes") or []
    for p in todos[:max_pfx or LG_MAX_PFX]:
        try:
            prefixos.append(lg_prefixo(p["prefix"], asn))
        except Exception as ex:  # noqa: BLE001
            prefixos.append({"prefixo": p["prefix"], "erro": str(ex)[:160]})
    prefixos.sort(key=lambda x: (x.get("familia", "v4"), x.get("prefixo")))
    grafos = {}
    for fam in ("v4", "v6"):
        try:
            g = lg_grafo(prefixos, asn, fam)
        except Exception:  # noqa: BLE001
            g = None
        if g:
            grafos[fam] = g
    esp = rs.get("announced_space") or {}
    return {"tipo": "asn", "asn": asn, "rotulo": rotulo, "nome": holder, "anunciado": bool(ov.get("announced")),
            "registro": (ov.get("block") or {}).get("desc", ""), "visib_v4": _lg_visib(rs.get("visibility"), "v4"), "visib_v6": _lg_visib(rs.get("visibility"), "v6"),
            "v4_prefixos": (esp.get("v4") or {}).get("prefixes", 0), "v4_ips": (esp.get("v4") or {}).get("ips", 0), "v6_prefixos": (esp.get("v6") or {}).get("prefixes", 0),
            "primeira": (rs.get("first_seen") or {}).get("time", ""), "upstreams": ups,
            "downstreams": sum(1 for n in nb.get("neighbours") or [] if n.get("type") == "right"), "prefixos": prefixos, "grafos": grafos, "prefixos_total": len(todos),
            "anunciados": [p["prefix"] for p in todos][:5000], "quando": agora_sp().strftime("%Y-%m-%d %H:%M:%S")}


def lg_confirmar(ant, novo):
    """Antes de dar um prefixo como retirado, confirma: o RIPEstat às vezes responde a lista incompleta e a consulta
    de um prefixo pode falhar. Só fica de fora o prefixo que, consultado de novo sozinho, não é mais visto saindo do AS."""
    if not ant or ant.get("pendente") or novo.get("tipo") != "asn":
        return
    asn = novo["asn"]
    pa = {p["prefixo"]: p for p in ant.get("prefixos") or [] if not p.get("erro")}
    pn = {p["prefixo"]: p for p in novo.get("prefixos") or []}
    anunciados = set(novo.get("anunciados") or [])
    mudou = False
    for pfx, velho in pa.items():
        atual = pn.get(pfx)
        if atual and not atual.get("erro"):
            continue
        if not atual and pfx in anunciados:  # continua anunciado, só ficou fora do limite de prefixos consultados
            novo["prefixos"].append(dict(velho, repetido=True))
            mudou = True
            continue
        try:
            conf = lg_prefixo(pfx, asn)
        except Exception:  # noqa: BLE001
            conf = None
        if conf is None:  # não deu para confirmar: mantém o último estado conhecido, sem alarmar
            nv = dict(velho, repetido=True)
        elif any(o["asn"] == asn for o in conf.get("origens") or []) and (conf.get("visib") or [0])[0] > 0:
            nv = dict(conf, confirmado=True)  # ainda visível: a lista veio incompleta
        else:
            continue  # confirmado: não é mais anunciado pelo AS
        if atual:
            novo["prefixos"][novo["prefixos"].index(atual)] = nv
        else:
            novo["prefixos"].append(nv)
        mudou = True
    if mudou:
        novo["prefixos"].sort(key=lambda x: (x.get("familia", "v4"), x.get("prefixo")))


def lg_prefixo_mon(obj, rotulo=""):
    """Prefixo ou IP monitorado, no mesmo formato da foto de um ASN (com um prefixo só)."""
    p = lg_prefixo(obj)
    if not p.get("origens"):
        raise RuntimeError("nenhum AS anunciando esse endereço ou prefixo")
    asn = p["origens"][0]["asn"]
    tot = sum((p.get("por_upstream") or {}).values()) or 1
    return {"tipo": "prefixo", "consulta": obj, "asn": asn, "rotulo": rotulo, "nome": p["origens"][0].get("nome") or lg_nome(asn), "anunciado": p.get("anunciado"),
            "registro": "", "visib_v4": p["visib"] if p.get("familia") == "v4" else [0, 0], "visib_v6": p["visib"] if p.get("familia") == "v6" else [0, 0],
            "v4_prefixos": int(p.get("familia") == "v4"), "v4_ips": 0, "v6_prefixos": int(p.get("familia") == "v6"), "primeira": p.get("primeira", ""),
            "upstreams": [{"asn": int(a), "nome": (p.get("nomes") or {}).get(str(a)) or lg_nome(a), "power": round(n / tot * 100), "v4": 0, "v6": 0}
                          for a, n in sorted((p.get("por_upstream") or {}).items(), key=lambda x: -x[1])],
            "downstreams": 0, "prefixos": [p], "grafos": {g["familia"]: g for g in [lg_grafo([p], asn, p.get("familia", "v4"))] if g},
            "prefixos_total": 1, "quando": agora_sp().strftime("%Y-%m-%d %H:%M:%S")}


def lg_coletar(quem=""):
    """Uma rodada por vez: se já houver uma em andamento (automática ou de outro usuário), não começa outra."""
    if not _lg_coleta_lock.acquire(blocking=False):
        return False
    try:
        _lg_coletar(quem)
    finally:
        _lg_coleta.update({"rodando": False})
        _lg_coleta_lock.release()
    return True


def _lg_coletar(quem):
    conf = cfg()
    objs = lg_lista_objs(conf)
    _lg_coleta.update({"rodando": True, "feitos": 0, "total": len(objs), "quem": quem, "inicio": agora_sp().strftime("%Y-%m-%d %H:%M:%S")})
    erros, ok = [], 0
    for o in objs:
        _lg_coleta["feitos"] = ok + len(erros)
        try:
            d = lg_asn(o["id"], o["rotulo"]) if o["tipo"] == "asn" else lg_prefixo_mon(o["id"], o["rotulo"])
            with closing(conectar()) as c:
                r = c.execute("SELECT dados FROM lg_estado WHERE chave=?", (o["chave"],)).fetchone()
            ant = json.loads(r["dados"]) if r else None
            lg_confirmar(ant, d)
            with _db_lock, closing(conectar()) as c, c:
                c.execute("INSERT OR REPLACE INTO lg_estado(chave, dados, quando) VALUES(?,?,?)", (o["chave"], json.dumps(d, ensure_ascii=False), d["quando"]))
            lg_registrar(d["asn"], ant, d, o["chave"])
            ok += 1
        except Exception as ex:  # noqa: BLE001
            erros.append(f"{o['chave'].replace('P:', '')}: {erro_saida(ex)[:300]}")
    asns = objs
    with _db_lock, closing(conectar()) as c, c:  # remove o que saiu da lista monitorada
        manter = {o["chave"] for o in objs}
        for r in c.execute("SELECT chave FROM lg_estado").fetchall():
            if r["chave"] not in manter:
                c.execute("DELETE FROM lg_estado WHERE chave=?", (r["chave"],))
    _lg_estado.update({"ok": (not erros) if asns else None, "quando": agora_sp().strftime("%Y-%m-%d %H:%M:%S"), "erro": "; ".join(erros)[:500]})
    threading.Thread(target=lg_preaquecer, args=(objs,), daemon=True, name="lg-preaquecer").start()
    batida("looking-glass", f"{ok} item(ns) consultado(s)" + (f", {len(erros)} com erro" if erros else ""))


def lg_preaquecer(objs):
    """Deixa pronto o que o Dashboard pede ao abrir (histórico de 7 dias e mapa), para a página carregar na hora."""
    with closing(conectar()) as c:
        est = {r["chave"]: json.loads(r["dados"]) for r in c.execute("SELECT chave, dados FROM lg_estado")}
    for o in objs:
        d = est.get(o["chave"])
        if not d:
            continue
        try:
            lg_historico(d["asn"], 7, None, None, o["chave"] if o["tipo"] == "prefixo" else None, _forcar=True)
        except Exception:  # noqa: BLE001
            pass
        try:
            lg_mapa([p["prefixo"] for p in d.get("prefixos") or [] if not p.get("erro") and p.get("prefixo")])
        except Exception:  # noqa: BLE001
            pass


def trabalhador_lg():
    time.sleep(15)
    while True:
        intervalo = 900
        try:
            conf = cfg()
            intervalo = max(5, min(240, int(conf.get("lg_intervalo_min") or 15))) * 60
            if conf.get("lg_ativo", "1") == "1" and lg_lista_objs(conf):
                lg_coletar()
            else:
                batida("looking-glass", "desligado" if conf.get("lg_ativo", "1") != "1" else "sem ASN monitorado")
        except Exception as ex:  # noqa: BLE001
            batida("looking-glass", f"erro: {str(ex)[:150]}")
        _lg_agora.wait(intervalo)
        _lg_agora.clear()


async def lg_api(req):
    conf = cfg()
    with closing(conectar()) as c:
        est = {r["chave"]: json.loads(r["dados"]) for r in c.execute("SELECT chave, dados FROM lg_estado")}
    itens = []
    for o in lg_lista_objs(conf):
        d = est.get(o["chave"])
        if d:
            d["rotulo"] = o["rotulo"] or d.get("rotulo", "")
        else:
            d = {"tipo": o["tipo"], "rotulo": o["rotulo"], "pendente": True, **({"asn": o["id"]} if o["tipo"] == "asn" else {"consulta": o["id"], "asn": 0})}
        d["chave"] = o["chave"]
        itens.append(d)
    return j({"ok": True, "ativo": conf.get("lg_ativo", "1") == "1", "intervalo_min": int(conf.get("lg_intervalo_min") or 15),
              "fonte": _lg_estado, "coleta": dict(_lg_coleta), "asns": itens})


async def lg_atualizar_api(req):
    if (m := exigir_operador(req)):
        return erro(m, 403)
    if not _lg_coleta["rodando"]:
        quem = req.state.usuario["usuario"] if req.state.usuario else ""
        _lg_coleta.update({"rodando": True, "feitos": 0, "total": 0, "quem": quem})  # já aparece para todos antes da thread começar
        threading.Thread(target=lg_coletar, args=(quem,), daemon=True, name="lg-manual").start()
    return j({"ok": True, "coleta": dict(_lg_coleta)})


async def lg_coleta_api(req):
    return j({"ok": True, "coleta": dict(_lg_coleta), "fonte": _lg_estado})


async def lg_consulta_api(req):
    q = (req.query_params.get("q") or "").strip()
    try:
        if re.fullmatch(r"(?i)(?:AS)?\d{1,10}", q):
            d = await run_in_threadpool(lg_asn, int(re.sub(r"(?i)^AS", "", q)))
        elif re.fullmatch(r"[0-9a-fA-F:.]+(?:/\d{1,3})?", q) and ("." in q or ":" in q):
            p = await run_in_threadpool(lg_prefixo, q)
            d = {"tipo": "prefixo", **p}
        else:
            return erro("Informe um ASN (ex.: AS266480), um prefixo (ex.: 170.82.68.0/23) ou um endereço IP.")
    except Exception as ex:  # noqa: BLE001
        return erro(f"Falha ao consultar o RIPEstat: {str(ex)[:200]}", 502)
    auditar(req, "looking-glass", "consultou no Looking Glass", q[:60], {})
    return j({"ok": True, "resultado": d})


async def lg_config_api(req):
    chaves = ("lg_ativo", "lg_intervalo_min", "lg_asns", "lg_url")
    if req.method == "GET":
        conf = cfg()
        return j({"ok": True, "config": {k: conf.get(k, CFG_PADRAO[k]) for k in chaves}, "fonte": _lg_estado})
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    novos = {}
    if "lg_ativo" in d:
        novos["lg_ativo"] = "1" if d["lg_ativo"] in (True, "1", 1) else "0"
    if "lg_intervalo_min" in d:
        try:
            n = int(d["lg_intervalo_min"])
        except (TypeError, ValueError):
            return erro("Intervalo inválido.")
        if not 5 <= n <= 240:
            return erro("O intervalo deve ficar entre 5 e 240 minutos.")
        novos["lg_intervalo_min"] = str(n)
    if "lg_asns" in d:
        linhas = [x.strip() for x in str(d["lg_asns"]).splitlines() if x.strip()]
        if len(linhas) > 30:
            return erro("Máximo de 30 itens monitorados.")
        ok_obj = lambda t: bool(re.fullmatch(r"(?i)(?:AS)?\d{1,10}", t)) or (bool(re.fullmatch(LG_RX_IP, t)) and ("." in t or ":" in t))
        ruins = [x for x in linhas if not ok_obj(x.split()[0])]
        if ruins:
            return erro(f"Item inválido: {ruins[0].split()[0][:40]}. Informe um ASN (AS266480), um IP ou um prefixo.")
        novos["lg_asns"] = "\n".join(linhas)
    if "lg_url" in d:
        u = str(d["lg_url"]).strip()
        if not re.match(r"^https?://[^\s/]+", u):
            return erro("Endereço do RIPEstat inválido.")
        novos["lg_url"] = u.rstrip("/")
    cfg_salvar(novos)
    auditar(req, "looking-glass", "alterou a configuração do Looking Glass", "", {k: v for k, v in novos.items()})
    _lg_agora.set()
    return j({"ok": True})


# ---- Looking Glass: histórico e eventos de roteamento
_lg_hist_cache = {}
LG_VIS_LIMITE = 95.0


def lg_hist_tabelas():
    with _db_lock, closing(conectar()) as c, c:
        c.execute("CREATE TABLE IF NOT EXISTS lg_hist(id INTEGER PRIMARY KEY, chave TEXT NOT NULL, quando TEXT NOT NULL, dados TEXT NOT NULL)")
        c.execute("CREATE INDEX IF NOT EXISTS ix_lg_hist ON lg_hist(chave, quando)")
        c.execute("CREATE TABLE IF NOT EXISTS lg_eventos(id INTEGER PRIMARY KEY, quando TEXT NOT NULL, asn INTEGER, prefixo TEXT, tipo TEXT, detalhe TEXT, sev TEXT)")
        c.execute("CREATE INDEX IF NOT EXISTS ix_lg_ev ON lg_eventos(asn, quando)")
        cols = {r[1] for r in c.execute("PRAGMA table_info(lg_eventos)")}
        if "extra" not in cols:
            c.execute("ALTER TABLE lg_eventos ADD COLUMN extra TEXT")
        if "chave" not in cols:
            c.execute("ALTER TABLE lg_eventos ADD COLUMN chave TEXT")


def _lg_pct(v):
    return round(v[0] / v[1] * 100, 1) if v and v[1] else None


def _lg_share(por):
    tot = sum((por or {}).values())
    return {str(a): round(n / tot * 100, 1) for a, n in (por or {}).items()} if tot else {}


def lg_diff(ant, novo):
    """Compara duas fotos do mesmo ASN e devolve eventos [(prefixo, tipo, detalhe, sev[, extra])]."""
    ev = []
    if not ant or ant.get("pendente"):
        return ev
    adj_a, adj_n = lg_adjacencias(ant.get("prefixos"), novo["asn"]), lg_adjacencias(novo.get("prefixos"), novo["asn"])
    nome_as = lambda a: f"AS{a}" + (f" {lgn.split(' - ', 1)[-1]}" if (lgn := _lg_nomes_mem.get(int(a)) or "") else "")
    perdas = sorted(((k, v) for k, v in adj_a.items() if v[0] >= LG_ADJ_MIN and k not in adj_n), key=lambda x: -x[1][0])[:6]
    novas = sorted(((k, v) for k, v in adj_n.items() if v[0] >= LG_ADJ_MIN and k not in adj_a), key=lambda x: -x[1][0])[:6]
    for (a, b), (n, pf) in perdas:
        ev.append((", ".join(sorted(pf))[:120], "Adjacency Lost", f"{nome_as(b)} deixou de receber as rotas via {nome_as(a)} ({n} caminho(s) antes)", "fa",
                   {"a": a, "b": b, "ini": ant.get("quando"), "fim": novo.get("quando"), "prefixos": sorted(pf)[:5]}))
    for (a, b), (n, pf) in novas:
        ev.append((", ".join(sorted(pf))[:120], "New Adjacency", f"{nome_as(b)} passou a receber as rotas via {nome_as(a)} ({n} caminho(s))", "al",
                   {"a": a, "b": b, "ini": ant.get("quando"), "fim": novo.get("quando"), "prefixos": sorted(pf)[:5], "nova": True}))
    nomes = {str(u["asn"]): u.get("nome", "") for u in (ant.get("upstreams") or []) + (novo.get("upstreams") or [])}
    nm = lambda a: f"AS{a}" + (f" {nomes.get(str(a))}" if nomes.get(str(a)) else "")
    ua, un = {str(u["asn"]) for u in ant.get("upstreams") or []}, {str(u["asn"]) for u in novo.get("upstreams") or []}
    for a in sorted(ua - un):
        ev.append(("", "Upstream Lost", f"{nm(a)} deixou de aparecer como upstream", "fa"))
    for a in sorted(un - ua):
        ev.append(("", "New Upstream", f"{nm(a)} passou a aparecer como upstream", "al"))
    pa = {p["prefixo"]: p for p in ant.get("prefixos") or [] if not p.get("erro")}
    pn = {p["prefixo"]: p for p in novo.get("prefixos") or [] if not p.get("erro")}
    def como(px):  # "visto por X% dos peers, via AS... e AS..."
        partes = []
        v = _lg_pct(px.get("visib"))
        if v is not None:
            partes.append(f"visto por {v:g}% dos peers")
        ups = sorted((px.get("por_upstream") or {}).items(), key=lambda x: -x[1])[:2]
        if ups:
            nn = px.get("nomes") or {}
            partes.append("via " + " e ".join(f"AS{a}" + (f" {nn.get(str(a)) or nomes.get(str(a)) or ''}".rstrip()) for a, _ in ups))
        return ", ".join(partes)
    for p in sorted(set(pa) - set(pn)):
        c_ = como(pa[p])
        ev.append((p, "Prefix Withdrawn", f"{nome_as(novo['asn'])} deixou de anunciar o prefixo" + (f". Antes era {c_}" if c_ else ""), "fa"))
    for p in sorted(set(pn) - set(pa)):
        c_ = como(pn[p])
        ev.append((p, "New Prefix", f"{nome_as(novo['asn'])} passou a anunciar o prefixo" + (f", {c_}" if c_ else ""), "al"))
    for p in sorted(set(pa) & set(pn)):
        a, n = pa[p], pn[p]
        va, vn = _lg_pct(a.get("visib")), _lg_pct(n.get("visib"))
        if va is not None and vn is not None:
            if vn < LG_VIS_LIMITE and va - vn >= 5:
                ev.append((p, "Visibility Drop", f"Visibilidade caiu de {va}% para {vn}%", "fa"))
            elif vn >= LG_VIS_LIMITE and va < LG_VIS_LIMITE:
                ev.append((p, "Visibility Restored", f"Visibilidade voltou de {va}% para {vn}%", "ok"))
        oa, on = {o["asn"] for o in a.get("origens") or []}, {o["asn"] for o in n.get("origens") or []}
        if oa != on and on:
            ev.append((p, "Origin Change", f"Origem mudou de {', '.join(f'AS{x}' for x in sorted(oa)) or '-'} para {', '.join(f'AS{x}' for x in sorted(on))}", "fa"))
        ma = {(m["prefixo"], m.get("origem")) for m in a.get("mais_especificos") or []}
        mn = {(m["prefixo"], m.get("origem")) for m in n.get("mais_especificos") or []}
        for m in sorted(mn - ma, key=str):
            if m[1] not in on:
                ev.append((p, "More-Specific Announced", f"{m[0]} anunciado por AS{m[1]}", "fa"))
        for m in sorted(ma - mn, key=str):
            if m[1] not in on:
                ev.append((p, "More-Specific Removed", f"{m[0]} de AS{m[1]} não é mais visto", "ok"))
        if (a.get("rpki") or "") != (n.get("rpki") or "") and a.get("rpki") not in ("", "?") and n.get("rpki") not in ("", "?"):
            ev.append((p, "RPKI Change", f"RPKI mudou de {a.get('rpki')} para {n.get('rpki')}", "fa" if str(n.get("rpki")).startswith("invalid") else "al"))
        sa, sn = _lg_share(a.get("por_upstream")), _lg_share(n.get("por_upstream"))
        if sa and sn:
            mudancas = [(k, sn.get(k, 0) - sa.get(k, 0)) for k in set(sa) | set(sn)]
            k, dlt = max(mudancas, key=lambda x: abs(x[1]))
            if abs(dlt) >= 20:
                ev.append((p, "Upstream Shift", f"{nm(k)} foi de {sa.get(k, 0):.0f}% para {sn.get(k, 0):.0f}% dos caminhos", "al"))
    return ev


def lg_registrar(asn, ant, novo, chave=None):
    chave = chave or f"AS{asn}"
    ev = lg_diff(ant, novo)
    snap = {"v4": _lg_pct(novo.get("visib_v4")), "ups": [u["asn"] for u in novo.get("upstreams") or []],
            "pfx": {p["prefixo"]: {"v": _lg_pct(p.get("visib")), "up": p.get("por_upstream") or {}, "o": [o["asn"] for o in p.get("origens") or []],
                                   "r": p.get("rpki") or ""} for p in novo.get("prefixos") or [] if not p.get("erro")}}
    with _db_lock, closing(conectar()) as c, c:
        c.execute("INSERT INTO lg_hist(chave, quando, dados) VALUES(?,?,?)", (chave, novo["quando"], json.dumps(snap, ensure_ascii=False)))
        for i, e in enumerate(ev):
            if e[1] == "New Prefix" and e[0]:  # tinha sumido antes? então "voltou", com o tempo fora
                r = c.execute("SELECT tipo, quando FROM lg_eventos WHERE chave=? AND prefixo=? AND tipo IN ('Prefix Withdrawn','New Prefix') ORDER BY quando DESC LIMIT 1", (chave, e[0])).fetchone()
                if r and r["tipo"] == "Prefix Withdrawn":
                    try:
                        mins = round((datetime.fromisoformat(novo["quando"]) - datetime.fromisoformat(r["quando"])).total_seconds() / 60)
                        fora = f"{mins} min" if mins < 120 else f"{mins // 60} h {mins % 60:02d} min"
                    except ValueError:
                        fora = ""
                    det = e[2].replace("passou a anunciar o prefixo", "voltou a anunciar o prefixo" + (f" após {fora}" if fora else ""), 1)
                    ev[i] = (e[0], e[1], det, e[3]) + tuple(e[4:])
        for e in ev:
            pfx, tipo, det, sev = e[:4]
            c.execute("INSERT INTO lg_eventos(quando, asn, prefixo, tipo, detalhe, sev, extra, chave) VALUES(?,?,?,?,?,?,?,?)",
                      (novo["quando"], asn, pfx, tipo, det[:300], sev, json.dumps(e[4], ensure_ascii=False) if len(e) > 4 else None, chave))
        corte = (agora_sp() - timedelta(days=120)).strftime("%Y-%m-%d %H:%M:%S")
        c.execute("DELETE FROM lg_hist WHERE quando < ?", (corte,))
        c.execute("DELETE FROM lg_eventos WHERE quando < ?", (corte,))
    for k, v in list(_lg_hist_cache.items()):
        if k[0] == asn:
            _lg_hist_cache[k] = (time.time() - 1000, v[1])


def _lg_utc(dt):
    return dt.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M")


_lg_hist_rodando = set()


def _lg_hist_bg(asn, dias, de, ate, chave_obj, chave):
    try:
        lg_historico(asn, dias, de, ate, chave_obj, _forcar=True)
    except Exception:  # noqa: BLE001
        pass
    finally:
        _lg_hist_rodando.discard(chave)


def lg_historico(asn, dias=7, de=None, ate=None, chave_obj=None, _forcar=False):
    """Histórico do ASN em um período: últimos N dias, ou de/até (horário local, para zoom e navegação no tempo)."""
    if de and ate:
        ini_dt = datetime.fromisoformat(de).replace(tzinfo=FUSO).astimezone(timezone.utc)
        fim_dt = min(datetime.fromisoformat(ate).replace(tzinfo=FUSO).astimezone(timezone.utc), datetime.now(timezone.utc))
        dias = max((fim_dt - ini_dt).total_seconds() / 86400, 1 / 24)
        chave = (asn, chave_obj, ini_dt.strftime("%Y%m%d%H%M"), fim_dt.strftime("%Y%m%d%H%M") if ate < agora_sp().strftime("%Y-%m-%dT%H:%M") else "agora")
    else:
        fim_dt = datetime.now(timezone.utc)
        ini_dt = fim_dt - timedelta(days=dias)
        chave = (asn, chave_obj, dias)
    ck = chave_obj or f"AS{asn}"
    hit = _lg_hist_cache.get(chave)
    if hit and not _forcar:
        idade = time.time() - hit[0]
        if idade < 900:
            return hit[1]
        if idade < 6 * 3600:  # velho: entrega na hora e atualiza por trás
            if chave not in _lg_hist_rodando:
                _lg_hist_rodando.add(chave)
                threading.Thread(target=_lg_hist_bg, args=(asn, dias, de, ate, chave_obj, chave), daemon=True, name="lg-hist").start()
            return hit[1]
    ini_l = ini_dt.astimezone(FUSO).strftime("%Y-%m-%d %H:%M:%S")
    fim_l = fim_dt.astimezone(FUSO).strftime("%Y-%m-%d %H:%M:%S")
    with closing(conectar()) as c:
        r = c.execute("SELECT dados FROM lg_estado WHERE chave=?", (ck,)).fetchone()
        atual = json.loads(r["dados"]) if r else {}
        hist = [(x["quando"], json.loads(x["dados"])) for x in c.execute("SELECT quando, dados FROM lg_hist WHERE chave=? AND quando>=? AND quando<=? ORDER BY quando", (ck, ini_l, fim_l))]
        evs = [dict(x) for x in c.execute("SELECT id, quando, prefixo, tipo, detalhe, sev, extra FROM lg_eventos WHERE (chave=? OR (chave IS NULL AND asn=? AND ? LIKE 'AS%')) AND quando>=? AND quando<=? ORDER BY quando DESC LIMIT 500",
                                          (ck, asn, ck, ini_l, fim_l))]
    so_pfx = (atual.get("prefixos") or [{}])[0].get("prefixo") if chave_obj else None
    for e in evs:
        e["fonte"] = "Phantom"
        e["momento"] = bool(e.pop("extra"))
    erros, vis, upd, ripe_fim = [], {}, {}, ""
    # visibilidade ao longo do tempo (RIPEstat routing-history: já traz o passado)
    try:
        rh = _lg_get("routing-history", resource=so_pfx or f"AS{asn}", starttime=_lg_utc(ini_dt - timedelta(hours=8)), endtime=_lg_utc(fim_dt))
        mx = rh.get("latest_max_ff_peers")
        for o in rh.get("by_origin") or []:
            if str(o.get("origin")) != str(asn):
                continue
            for p in o.get("prefixes") or []:
                pfx = p.get("prefix")
                if so_pfx and pfx != so_pfx:
                    continue
                den = (mx.get("v6" if ":" in pfx else "v4") if isinstance(mx, dict) else mx) or 0
                segs = []
                for t in sorted(p.get("timelines") or [], key=lambda x: x.get("starttime", "")):
                    pct = round(t.get("full_peers_seeing", 0) / den * 100, 1) if den else None
                    segs.append([_lg_dt(t["starttime"]), _lg_dt(t["endtime"]), min(pct, 100.0) if pct is not None else None])
                    ripe_fim = max(ripe_fim, segs[-1][1])
                vis[pfx] = segs
        if len(vis) > 12:  # ASN grande: mantém os 12 prefixos com menor visibilidade mínima
            pior = sorted(vis, key=lambda k: min([x[2] for x in vis[k] if x[2] is not None] or [100]))[:12]
            vis = {k: vis[k] for k in sorted(pior)}
    except Exception as ex:  # noqa: BLE001
        erros.append(f"routing-history: {str(ex)[:120]}")
    # eventos tirados do histórico do RIPEstat (antes do Phantom existir também)
    for pfx, segs in vis.items():
        for i, (a, b, pct) in enumerate(segs):
            if pct is not None and pct < LG_VIS_LIMITE:
                evs.append({"quando": a, "prefixo": pfx, "tipo": "Visibility Drop", "detalhe": f"Visibilidade em {pct}% até {b[8:10]}/{b[5:7]} {b[11:16]}", "sev": "fa", "fonte": "RIPEstat"})
            if i and a and segs[i - 1][1]:
                try:
                    gap = (datetime.fromisoformat(a) - datetime.fromisoformat(segs[i - 1][1])).total_seconds()
                except ValueError:
                    gap = 0
                if gap > 3600:
                    evs.append({"quando": segs[i - 1][1], "prefixo": pfx, "tipo": "Prefix Withdrawn", "detalhe": f"Sem anúncio até {a[8:10]}/{a[5:7]} {a[11:16]}", "sev": "fa", "fonte": "RIPEstat"})
    # outras origens e mais específicos de terceiros no período (por prefixo)
    prefixos = sorted(set(vis) | {p["prefixo"] for p in atual.get("prefixos") or [] if not p.get("erro")})
    for pfx in prefixos[:12]:
        try:
            rp = _lg_get("routing-history", resource=pfx, starttime=_lg_utc(ini_dt - timedelta(hours=8)), endtime=_lg_utc(fim_dt))
            for o in rp.get("by_origin") or []:
                if str(o.get("origin")) == str(asn):
                    continue
                for p in o.get("prefixes") or []:
                    for t in p.get("timelines") or []:
                        tipo = "Origin Change" if p.get("prefix") == pfx else "More-Specific Announced"
                        evs.append({"quando": _lg_dt(t["starttime"]), "prefixo": pfx, "tipo": tipo,
                                    "detalhe": f"{p.get('prefix')} anunciado por AS{o.get('origin')} até {_lg_dt(t['endtime'])[8:10]}/{_lg_dt(t['endtime'])[5:7]} {_lg_dt(t['endtime'])[11:16]}",
                                    "sev": "fa", "fonte": "RIPEstat"})
        except Exception as ex:  # noqa: BLE001
            erros.append(f"{pfx}: {str(ex)[:100]}")
        try:
            ua = _lg_get("bgp-update-activity", resource=pfx, starttime=_lg_utc(ini_dt), endtime=_lg_utc(fim_dt))
            for u in ua.get("updates") or []:
                k = _lg_dt(u["starttime"])
                a = upd.setdefault(k, [0, 0])
                a[0] += u.get("announcements", 0)
                a[1] += u.get("withdrawals", 0)
            upd_passo = ua.get("sampling_period") or 0
        except Exception as ex:  # noqa: BLE001
            erros.append(f"updates {pfx}: {str(ex)[:100]}")
            upd_passo = 0
    # gravações do próprio Phantom deixam a ponta recente mais fina que o RIPEstat (que fecha a cada 8 h)
    base_pfx = set(vis)
    for q, s in hist:
        if ripe_fim and q <= ripe_fim:
            continue
        for pfx, x in (s.get("pfx") or {}).items():
            if x.get("v") is None or (base_pfx and pfx not in base_pfx) or (not base_pfx and len(vis) >= 12 and pfx not in vis):
                continue
            segs = vis.setdefault(pfx, [])
            if segs and segs[-1][2] == x["v"]:
                segs[-1][1] = q
            else:
                if segs:
                    segs[-1][1] = q
                segs.append([q, q, x["v"]])
    serie_up, total_up = [], {}
    for q, s in hist:
        agg = {}
        for x in (s.get("pfx") or {}).values():
            for a, n in (x.get("up") or {}).items():
                agg[a] = agg.get(a, 0) + n
                total_up[a] = total_up.get(a, 0) + n
        serie_up.append({"t": q, "up": agg})
    top_up = set(sorted(total_up, key=lambda a: -total_up[a])[:6])  # ASN com muitos upstreams: 6 principais e o resto em "Outros"
    for x in serie_up:
        agg = {}
        for a, n in x["up"].items():
            k = a if a in top_up else "outros"
            agg[k] = agg.get(k, 0) + n
        x["up"] = _lg_share(agg)
    evs.sort(key=lambda e: e["quando"] or "", reverse=True)
    vistos, unicos = set(), []
    for e in evs:
        k = (e["quando"][:16], e["prefixo"], e["tipo"], e["fonte"])
        if k not in vistos:
            vistos.add(k)
            unicos.append(e)
    nomes = {str(u["asn"]): u.get("nome", "") for u in atual.get("upstreams") or []}
    for p in atual.get("prefixos") or []:
        nomes.update({k: v for k, v in (p.get("nomes") or {}).items() if v})
    evs = [e for e in evs if ini_l <= (e.get("quando") or "") <= fim_l] if de else evs
    out = {"asn": asn, "nome": atual.get("nome", "") or lg_nome(asn), "dias": dias, "ini": ini_l, "fim": fim_l,
           "visib": vis, "updates": sorted([[k, a, w] for k, (a, w) in upd.items()]), "updates_passo": upd_passo if prefixos else 0,
           "upstreams": serie_up, "nomes": nomes, "eventos": unicos[:400], "gravacoes": len(hist), "erros": erros[:5]}
    _lg_hist_cache[chave] = (time.time(), out)
    return out


async def lg_historico_api(req):
    q = req.query_params
    try:
        asn = int(re.sub(r"(?i)^AS", "", q.get("asn") or ""))
    except ValueError:
        return erro("ASN inválido.")
    dias = int(q.get("dias")) if q.get("dias") in ("1", "7", "30") else 7
    chave_obj = q.get("chave") or None
    if chave_obj and chave_obj not in {o["chave"] for o in lg_lista_objs()}:
        return erro("Item não monitorado.")
    de, ate = (q.get("de") or "").replace(" ", "T")[:16], (q.get("ate") or "").replace(" ", "T")[:16]
    if de or ate:
        try:
            d1, d2 = datetime.fromisoformat(de), datetime.fromisoformat(ate)
        except ValueError:
            return erro("Período inválido.")
        if d2 <= d1 or (d2 - d1).days > 120:
            return erro("O período deve ter fim depois do início e no máximo 120 dias.")
    try:
        return j({"ok": True, **(await run_in_threadpool(lg_historico, asn, dias, de or None, ate or None, chave_obj))})
    except Exception as ex:  # noqa: BLE001
        return erro(f"Falha ao montar o histórico: {str(ex)[:200]}", 502)



# ---- Looking Glass: ASN avulso no Dashboard, comparação do grafo com o passado e momento exato
_lg_avulso = {}


def lg_asn_dados(asn):
    """Foto do ASN: monitorado vem do banco; outro ASN é consultado na hora (cache de 10 min)."""
    with closing(conectar()) as c:
        r = c.execute("SELECT dados FROM lg_estado WHERE chave=?", (f"AS{asn}",)).fetchone()
    if r:
        return json.loads(r["dados"]), True
    if asn in _lg_avulso and time.time() - _lg_avulso[asn][0] < 600:
        return _lg_avulso[asn][1], False
    d = lg_asn(asn, max_pfx=20)
    _lg_avulso[asn] = (time.time(), d)
    for k in [k for k, v in _lg_avulso.items() if time.time() - v[0] > 1800]:
        _lg_avulso.pop(k, None)
    return d, False


async def lg_asn_api(req):
    q = (req.query_params.get("q") or "").strip()
    try:
        if re.fullmatch(r"(?i)(?:AS)?\d{1,10}", q):
            asn, foco = int(re.sub(r"(?i)^AS", "", q)), ""
        elif re.fullmatch(r"[0-9a-fA-F:.]+(?:/\d{1,3})?", q) and ("." in q or ":" in q):
            p = await run_in_threadpool(lg_prefixo, q)
            if not p.get("origens"):
                return erro("Nenhum AS anunciando esse endereço ou prefixo agora.")
            asn = p["origens"][0]["asn"]
            p["grafos"] = {g["familia"]: g for g in [await run_in_threadpool(lg_grafo, [p], asn, p["familia"])] if g}
            return j({"ok": True, "prefixo": p, "consulta": q, "asn_origem": asn, "nome_origem": p["origens"][0].get("nome") or lg_nome(asn),
                      "monitorado": asn in dict(lg_lista_asns())})
        else:
            return erro("Informe um ASN (ex.: AS266480), um prefixo ou um endereço IP.")
        d, monit = await run_in_threadpool(lg_asn_dados, asn)
    except Exception as ex:  # noqa: BLE001
        return erro(f"Falha ao consultar o RIPEstat: {str(ex)[:200]}", 502)
    rot = dict(lg_lista_asns()).get(asn, "")
    return j({"ok": True, "asn": {**d, "rotulo": rot or d.get("rotulo", "")}, "monitorado": monit, "foco": foco})


def _lg_iso_utc(local):
    return datetime.fromisoformat(local).replace(tzinfo=FUSO).astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%S")


def _lg_estado_paths(pfx, quando_utc=None):
    kw = {"resource": pfx}
    if quando_utc:
        kw["timestamp"] = quando_utc
    st = _lg_get("bgp-state", **kw)
    return {x.get("source_id"): x.get("path") or [] for x in st.get("bgp_state") or []}


def lg_comparar(asn, horas=None, quando=None):
    d, _ = lg_asn_dados(asn)
    if quando:
        ts_local = quando.replace("T", " ")[:16] + ":00"
    else:
        ts_local = (agora_sp() - timedelta(hours=horas)).strftime("%Y-%m-%d %H:%M:%S")
    ts = _lg_iso_utc(ts_local)
    out = {"asn": asn, "antes": ts_local, "agora": agora_sp().strftime("%Y-%m-%d %H:%M:%S"), "grafos": {}, "mudancas": {}, "erros": []}
    por_fam = {"v4": ([], []), "v6": ([], [])}
    for p in [x for x in d.get("prefixos") or [] if not x.get("erro")][:20]:
        try:
            agora_p, antes_p = _lg_estado_paths(p["prefixo"]), _lg_estado_paths(p["prefixo"], ts)
        except Exception as ex:  # noqa: BLE001
            out["erros"].append(f"{p['prefixo']}: {str(ex)[:120]}")
            continue
        fam = "v6" if ":" in p["prefixo"] else "v4"
        por_fam[fam][0].extend(agora_p.values())
        por_fam[fam][1].extend(antes_p.values())
    for fam, (pa, pb) in por_fam.items():
        if not pa and not pb:
            continue
        ca, cb = _lg_contar(pa, asn), _lg_contar(pb, asn)
        g = _lg_montar(asn, fam, ca, cb, total=len(pa))
        if g:
            g["caminhos_antes"] = len(pb)
            out["grafos"][fam] = g
        mud = []
        for k in set(ca[2]) | set(cb[2]):
            n, a = ca[2].get(k, 0), cb[2].get(k, 0)
            if n != a and (a >= 2 or n >= 2):
                mud.append({"a": int(k[0]), "b": int(k[1]), "antes": a, "agora": n,
                            "tipo": "Adjacency Lost" if not n else "New Adjacency" if not a else "Changed"})
        mud.sort(key=lambda m: (m["tipo"] == "Changed", -abs(m["agora"] - m["antes"])))
        for m in mud[:30]:
            m["nome_a"], m["nome_b"] = lg_nome(m["a"]), lg_nome(m["b"])
        out["mudancas"][fam] = mud[:30]
    return out


async def lg_comparar_api(req):
    q = req.query_params
    try:
        asn = int(re.sub(r"(?i)^AS", "", q.get("asn") or ""))
    except ValueError:
        return erro("ASN inválido.")
    quando = q.get("quando") or ""
    if quando and not re.fullmatch(r"\d{4}-\d{2}-\d{2}[T ]\d{2}:\d{2}(:\d{2})?", quando):
        return erro("Data e hora inválidas.")
    horas = float(q.get("horas") or 0)
    if not quando and not 0 < horas <= 24 * 90:
        return erro("Período inválido.")
    try:
        return j({"ok": True, **(await run_in_threadpool(lg_comparar, asn, horas, quando))})
    except Exception as ex:  # noqa: BLE001
        return erro(f"Falha ao comparar: {str(ex)[:200]}", 502)


def lg_momento(ev):
    x = json.loads(ev["extra"] or "{}")
    a, b = str(x.get("a")), str(x.get("b"))
    ini, fim = _lg_iso_utc(x["ini"]), _lg_iso_utc(x["fim"])
    tem = lambda path: (lambda inv: any(inv[i] == a and inv[i + 1] == b for i in range(len(inv) - 1)))(_lg_limpa_path(path, ev["asn"]) or [])
    trans = []
    for pfx in x.get("prefixos") or []:
        estado = _lg_estado_paths(pfx, ini)
        up = _lg_get("bgp-updates", resource=pfx, starttime=ini, endtime=fim)
        for u in sorted(up.get("updates") or [], key=lambda u: u.get("timestamp", "")):
            src = (u.get("attrs") or {}).get("source_id") or u.get("source_id")
            antes = estado.get(src)
            depois = (u.get("attrs") or {}).get("path") if u.get("type") == "A" else None
            ta, td = bool(antes) and tem(antes), bool(depois) and tem(depois)
            if ta != td:
                trans.append({"quando": _lg_dt(u.get("timestamp", "")), "prefixo": pfx, "peer": src,
                              "tipo": ("Withdrawn" if depois is None else "Path Change") if ta else "Path Added",
                              "antes": " ".join(map(str, antes or [])), "depois": " ".join(map(str, depois or []))})
            if depois is None:
                estado.pop(src, None)
            else:
                estado[src] = depois
    trans.sort(key=lambda t: t["quando"])
    return {"a": int(a), "b": int(b), "nome_a": lg_nome(a), "nome_b": lg_nome(b), "ini": x["ini"], "fim": x["fim"], "nova": bool(x.get("nova")),
            "transicoes": trans[:200], "total": len(trans)}


async def lg_momento_api(req):
    try:
        eid = int(req.query_params.get("id") or 0)
    except ValueError:
        return erro("Evento inválido.")
    with closing(conectar()) as c:
        ev = c.execute("SELECT * FROM lg_eventos WHERE id=?", (eid,)).fetchone()
    if not ev or not ev["extra"]:
        return erro("Evento sem detalhe de adjacência.", 404)
    try:
        return j({"ok": True, "tipo": ev["tipo"], "detalhe": ev["detalhe"], **(await run_in_threadpool(lg_momento, dict(ev)))})
    except Exception as ex:  # noqa: BLE001
        return erro(f"Falha ao consultar os updates: {str(ex)[:200]}", 502)



# ---- Looking Glass: como o ASN estava em um instante do passado (bgp-state)
_lg_inst_cache = {}


def lg_instante(asn, quando_local, so_prefixo=None):
    quando_local = quando_local.replace("T", " ")[:16] + ":00"
    ck = (asn, quando_local[:16], so_prefixo)
    if ck in _lg_inst_cache and time.time() - _lg_inst_cache[ck][0] < 1800:
        return _lg_inst_cache[ck][1]
    t = datetime.fromisoformat(quando_local).replace(tzinfo=FUSO).astimezone(timezone.utc)
    ts = t.strftime("%Y-%m-%dT%H:%M:%S")
    def janela(h):
        return (t - timedelta(hours=h)).strftime("%Y-%m-%dT%H:%M"), (t + timedelta(hours=h)).strftime("%Y-%m-%dT%H:%M")
    if so_prefixo:
        pfx = [so_prefixo]
    else:
        # o RIPEstat agrupa os anúncios em faixas de 8 h: pede uma janela larga e confirma pelo bgp-state de cada prefixo
        ap = _lg_get("announced-prefixes", resource=f"AS{asn}", starttime=janela(12)[0], endtime=janela(12)[1])
        pfx = [p["prefix"] for p in ap.get("prefixes") or []]
        if not pfx:
            with closing(conectar()) as c:
                r = c.execute("SELECT dados FROM lg_estado WHERE chave=?", (f"AS{asn}",)).fetchone()
            pfx = [p["prefixo"] for p in (json.loads(r["dados"]).get("prefixos") or [])] if r else []
    # visibilidade daquele período (routing-history traz full_peers_seeing por faixa de tempo)
    vis, den = {}, {}
    try:
        rh = _lg_get("routing-history", resource=so_prefixo or f"AS{asn}", starttime=janela(24)[0], endtime=janela(12)[1])
        mx = rh.get("latest_max_ff_peers")
        for o in rh.get("by_origin") or []:
            if str(o.get("origin")) != str(asn):
                continue
            for p in o.get("prefixes") or []:
                d = (mx.get("v6" if ":" in p["prefix"] else "v4") if isinstance(mx, dict) else mx) or 0
                for tl in p.get("timelines") or []:
                    if _lg_dt(tl["starttime"]) <= quando_local <= _lg_dt(tl["endtime"]):
                        vis[p["prefix"]] = [int(tl.get("full_peers_seeing") or 0), int(d)]
    except Exception:  # noqa: BLE001
        pass
    prefixos, todos_paths = [], {"v4": [], "v6": []}
    for p in sorted(pfx)[:LG_MAX_PFX]:
        fam = "v6" if ":" in p else "v4"
        try:
            st = _lg_get("bgp-state", resource=p, timestamp=ts)
        except Exception as ex:  # noqa: BLE001
            prefixos.append({"prefixo": p, "erro": str(ex)[:160]})
            continue
        rotas = st.get("bgp_state") or []
        if not rotas and not so_prefixo:
            continue  # prefixo da janela que não estava anunciado naquele instante
        origens, por_up, caminhos, rrcs = {}, {}, [], set()
        for r in rotas:
            path = [str(x) for x in r.get("path") or []]
            if not path:
                continue
            origens[path[-1]] = origens.get(path[-1], 0) + 1
            inv = _lg_limpa_path(path, asn)
            if inv and len(inv) > 1:
                por_up[int(inv[1])] = por_up.get(int(inv[1]), 0) + 1
            rrc = f"RRC{(r.get('source_id') or '??')[:2]}"
            rrcs.add(rrc)
            caminhos.append({"rrc": rrc, "local": "", "path": " ".join(path), "up": int(inv[1]) if inv and len(inv) > 1 else None, "atualizado": ""})
            todos_paths[fam].append(path)
        prefixos.append({"prefixo": p, "familia": fam, "anunciado": bool(rotas), "origens": [{"asn": int(a), "nome": lg_nome(a)} for a in sorted(origens, key=lambda k: -origens[k])],
                         "rpki": "", "roas": [], "visib": vis.get(p) or [len({r.get("source_id") for r in rotas}), 0], "primeira": "", "mais_especificos": [],
                         "por_upstream": por_up, "coletores": len(rrcs), "caminhos": caminhos[:600],
                         "nomes": {str(a): lg_nome(a) for a in sorted(por_up, key=lambda k: -por_up[k])[:8]}})
    agg = {}
    for p in prefixos:
        for a, n in (p.get("por_upstream") or {}).items():
            agg[a] = agg.get(a, 0) + n
    grafos = {}
    for fam, paths in todos_paths.items():
        if paths:
            g = _lg_montar(asn, fam, _lg_contar(paths, asn), total=len(paths))
            if g:
                grafos[fam] = g
    v4 = [p for p in prefixos if p.get("familia") == "v4" and not p.get("erro")]
    vv = [p["visib"] for p in v4 if p.get("visib") and p["visib"][1]]
    out = {"tipo": "asn", "instante": quando_local[:16].replace("T", " "), "asn": asn, "nome": lg_nome(asn), "anunciado": any(p.get("anunciado") for p in prefixos),
           "registro": "", "visib_v4": [max(x[0] for x in vv), vv[0][1]] if vv else [0, 0], "visib_v6": [0, 0],
           "v4_prefixos": len(v4), "v4_ips": sum(2 ** (32 - int(p["prefixo"].split("/")[1])) for p in v4 if "/" in p["prefixo"]),
           "v6_prefixos": sum(1 for p in prefixos if p.get("familia") == "v6"), "primeira": "",
           "upstreams": [{"asn": a, "nome": lg_nome(a), "power": n, "v4": 0, "v6": 0} for a, n in sorted(agg.items(), key=lambda x: -x[1])],
           "downstreams": 0, "prefixos": prefixos, "grafos": grafos, "prefixos_total": len(prefixos), "quando": quando_local[:16].replace("T", " ") + ":00"}
    if so_prefixo:
        out["tipo"], out["foco_prefixo"] = "prefixo", so_prefixo
    _lg_inst_cache[ck] = (time.time(), out)
    return out


async def lg_instante_api(req):
    q = req.query_params
    try:
        asn = int(re.sub(r"(?i)^AS", "", q.get("asn") or ""))
        quando = (q.get("quando") or "").replace(" ", "T")[:16]
        dt = datetime.fromisoformat(quando)
    except ValueError:
        return erro("Informe o ASN e uma data e hora válidas.")
    if dt > agora_sp().replace(tzinfo=None):
        return erro("Escolha um momento no passado.")
    pfx = (q.get("prefixo") or "").strip()
    if pfx and not re.fullmatch(r"[0-9a-fA-F:.]+/\d{1,3}", pfx):
        return erro("Prefixo inválido.")
    try:
        return j({"ok": True, "asn": await run_in_threadpool(lg_instante, asn, quando, pfx or None)})
    except Exception as ex:  # noqa: BLE001
        return erro(f"Falha ao consultar o RIPEstat: {str(ex)[:200]}", 502)



# ---- Looking Glass: mapa dos coletores RIS (quem enxerga cada prefixo, por localidade)
_lg_mapa_cache = {}


def _lg_regiao(lat, lon):
    if lon is None:
        return "Outros"
    return "Américas" if lon < -30 else ("Europa e África" if lon < 60 else "Ásia e Oceania")


def lg_mapa(prefixos):
    col = {}
    erros = []
    for pfx in prefixos[:12]:
        try:
            if pfx in _lg_mapa_cache and time.time() - _lg_mapa_cache[pfx][0] < 1200:
                v = _lg_mapa_cache[pfx][1]
            else:
                v = _lg_get("visibility", resource=pfx)
                _lg_mapa_cache[pfx] = (time.time(), v)
        except Exception as ex:  # noqa: BLE001
            erros.append(f"{pfx}: {str(ex)[:120]}")
            continue
        fam = "ipv6" if ":" in pfx else "ipv4"
        for x in v.get("visibilities") or []:
            pr = x.get("probe") or {}
            nome = pr.get("name") or "?"
            c = col.setdefault(nome, {"rrc": nome, "cidade": pr.get("city") or "", "pais": pr.get("country") or "", "lat": pr.get("latitude"), "lon": pr.get("longitude"),
                                      "ixp": pr.get("ixp") or "", "peers": pr.get(f"{fam}_peer_count") or 0, "regiao": _lg_regiao(pr.get("latitude"), pr.get("longitude")), "prefixos": {}})
            total = int(x.get(f"{fam}_full_table_peer_count") or 0)
            nao = x.get(f"{fam}_full_table_peers_not_seeing") or []
            asns = []
            for n in nao:
                a = n.get("asn") if isinstance(n, dict) else n
                if a is not None and a not in asns:
                    asns.append(a)
            c["prefixos"][pfx] = [max(total - len(nao), 0), total, asns[:15]]
    return {"coletores": sorted(col.values(), key=lambda c: c["rrc"]), "erros": erros, "quando": agora_sp().strftime("%Y-%m-%d %H:%M:%S")}


async def lg_mapa_api(req):
    pfx = [x.strip() for x in (req.query_params.get("prefixos") or "").split(",") if x.strip()]
    if not pfx or any(not re.fullmatch(r"[0-9a-fA-F:.]+/\d{1,3}", x) for x in pfx):
        return erro("Informe os prefixos.")
    try:
        return j({"ok": True, **(await run_in_threadpool(lg_mapa, pfx))})
    except Exception as ex:  # noqa: BLE001
        return erro(f"Falha ao consultar o RIPEstat: {str(ex)[:200]}", 502)



# ---- Home: card "Status das rotas" (itens monitorados do Looking Glass)
LG_HOME_HORAS = 6
LG_EV_GRAVE = {"Adjacency Lost", "Upstream Lost", "Origin Change", "More-Specific Announced", "Prefix Withdrawn", "Visibility Drop"}
LG_EV_ATENCAO = {"Upstream Shift", "New Upstream", "New Adjacency", "New Prefix", "RPKI Change"}


LG_VOLTA = {"Prefix Withdrawn": "New Prefix", "Visibility Drop": "Visibility Restored", "Upstream Lost": "New Upstream", "Adjacency Lost": "New Adjacency"}


def _lg_ev_alvo(e):
    """O que o evento afeta, para casar a queda com a volta: prefixo, ou os ASNs citados no detalhe."""
    if e["tipo"] in ("Upstream Lost", "New Upstream", "Adjacency Lost", "New Adjacency"):
        return tuple(re.findall(r"AS(\d+)", e.get("detalhe") or "")[:2])
    return e.get("prefixo") or ""


def lg_graves_abertos(evs):
    """Eventos graves sem a volta correspondente depois deles (mais recentes primeiro) e o horário da última normalização."""
    abertos, normalizado = {}, ""
    for e in sorted(evs, key=lambda x: x["quando"]):
        if e["tipo"] in LG_EV_GRAVE:
            abertos[(e["tipo"], _lg_ev_alvo(e))] = e
        for grave, volta in LG_VOLTA.items():
            if e["tipo"] == volta and abertos.pop((grave, _lg_ev_alvo(e)), None):
                normalizado = e["quando"]
    return sorted(abertos.values(), key=lambda x: x["quando"], reverse=True), normalizado


def lg_resumo_home():
    objs = lg_lista_objs()
    if not objs:
        return None
    desde = (agora_sp() - timedelta(hours=LG_HOME_HORAS)).strftime("%Y-%m-%d %H:%M:%S")
    with closing(conectar()) as c:
        est = {r["chave"]: json.loads(r["dados"]) for r in c.execute("SELECT chave, dados FROM lg_estado")}
        evs = [dict(r) for r in c.execute("SELECT quando, asn, prefixo, tipo, detalhe, sev, chave FROM lg_eventos WHERE quando>=? ORDER BY quando DESC", (desde,))]
    out = []
    for o in objs:
        d = est.get(o["chave"])
        titulo = f"AS{o['id']}" if o["tipo"] == "asn" else str(o["id"])
        if not d:
            out.append({"chave": o["chave"], "q": titulo, "titulo": titulo, "rotulo": o["rotulo"], "estado": "ds", "status": "Aguardando consulta", "eventos": []})
            continue
        pfx = [p for p in d.get("prefixos") or [] if not p.get("erro")]
        vis = [round(p["visib"][0] / p["visib"][1] * 100, 1) for p in pfx if p.get("visib") and p["visib"][1]]
        vmin = min(vis) if vis else None
        meus, vistos = [], set()
        for e in evs:
            if (e.get("chave") or f"AS{e['asn']}") == o["chave"] and e["sev"] != "ok" and (e["tipo"], e["detalhe"]) not in vistos:
                vistos.add((e["tipo"], e["detalhe"]))
                meus.append(e)
        meus = meus[:5]
        abertos, normalizado = lg_graves_abertos([e for e in evs if (e.get("chave") or f"AS{e['asn']}") == o["chave"]])
        atuais = []  # condições que valem agora, mesmo sem evento recente
        for p in pfx:
            if len(p.get("origens") or []) > 1:
                atuais.append(("MOAS", f"{p['prefixo']} com mais de uma origem"))
            outros = [m for m in p.get("mais_especificos") or [] if m.get("origem") not in {x["asn"] for x in p.get("origens") or []}]
            if outros:
                atuais.append(("More-Specific", f"{outros[0]['prefixo']} anunciado por AS{outros[0]['origem']}"))
            if str(p.get("rpki")).startswith("invalid"):
                atuais.append(("RPKI Invalid", f"{p['prefixo']} contradiz a ROA"))
        grave = atuais or abertos or (vmin is not None and vmin < 80)
        atencao = meus or (vmin is not None and vmin < LG_VIS_LIMITE)
        estado = "fa" if grave else "al" if atencao else "ok"
        status = (atuais[0][0] if atuais else abertos[0]["tipo"] if abertos else f"Normalizado às {normalizado[11:16]}" if normalizado
                  else meus[0]["tipo"] if meus else (f"Visibility {vmin}%" if vmin is not None else "Sem prefixos"))
        tot = {}
        for p in pfx:
            for a, n in (p.get("por_upstream") or {}).items():
                tot[a] = tot.get(a, 0) + n
        st = sum(tot.values()) or 1
        nomes = {str(u["asn"]): u.get("nome", "") for u in d.get("upstreams") or []}
        out.append({"chave": o["chave"], "q": titulo, "titulo": titulo, "rotulo": o["rotulo"] or (d.get("nome") or "")[:40], "estado": estado, "status": status, "vis": vmin,
                    "prefixo": pfx[0]["prefixo"] if o["tipo"] == "prefixo" and pfx else "", "n_prefixos": len(pfx),
                    "rpki": sorted({p.get("rpki") or "" for p in pfx}), "quando": d.get("quando", ""),
                    "upstreams": [{"asn": int(a), "nome": nomes.get(str(a), ""), "pct": round(n / st * 100)} for a, n in sorted(tot.items(), key=lambda x: -x[1])[:3]],
                    "atuais": [{"tipo": t, "detalhe": x} for t, x in atuais[:3]],
                    "eventos": [{"quando": e["quando"], "tipo": e["tipo"], "detalhe": e["detalhe"], "sev": e["sev"]} for e in meus[:3]]})
    ordem = {"fa": 0, "al": 1, "ds": 2, "ok": 3}
    return {"itens": sorted(out, key=lambda x: ordem[x["estado"]]), "horas": LG_HOME_HORAS}


# Teste de circuito sem duplicar: com várias pessoas (e o monitor) pedindo o mesmo circuito ao mesmo tempo,
# só um teste vai ao equipamento; os outros reaproveitam o que está em andamento ou o que foi feito há menos de 20 s.
TESTE_REUSO_SEG = 20
_testes_andamento, _testes_lk = {}, threading.Lock()


def _teste_recente(cid):
    with closing(conectar()) as c:
        r = c.execute("SELECT teste_ok, teste_quando, teste_txt, teste_motivo, teste_saida, teste_por, teste_comando FROM circuitos WHERE id=?", (cid,)).fetchone()
    if not r or r["teste_ok"] is None or not r["teste_quando"]:
        return None
    try:
        idade = (datetime.now(FUSO).replace(tzinfo=None) - datetime.fromisoformat(r["teste_quando"])).total_seconds()
    except ValueError:
        return None
    if not 0 <= idade <= TESTE_REUSO_SEG:
        return None
    return {"ok": bool(r["teste_ok"]), "resumo": r["teste_txt"], "motivo": r["teste_motivo"], "saida": r["teste_saida"] or "", "comando": r["teste_comando"] or "",
            "quando": r["teste_quando"], "por": r["teste_por"], "dur_ms": 0}


def teste_reaproveitar(cid, esperar=120):
    """Resultado de um teste em andamento (espera terminar) ou recente; None se precisa testar."""
    with _testes_lk:
        x = _testes_andamento.get(cid)
    if x:
        x["ev"].wait(esperar)
        if x["res"]:
            return x["res"]
    return _teste_recente(cid)


def teste_unico(circ, cred, quem, origem):
    """Roda o teste (e grava) a menos que já exista um em andamento ou recente. Devolve (resultado, reaproveitado)."""
    cid = circ["id"]
    with _testes_lk:
        x = _testes_andamento.get(cid)
        dono = x is None
        if dono:
            rec = _teste_recente(cid)
            if rec:
                return rec, True
            x = _testes_andamento[cid] = {"ev": threading.Event(), "res": None}
    if not dono:
        x["ev"].wait(120)
        return (x["res"], True) if x["res"] else (teste_reaproveitar(cid, 0) or {"ok": False, "resumo": "sem conexão", "motivo": "o teste em andamento não terminou",
                                                                                 "saida": "", "comando": "", "dur_ms": 0, "quando": agora(), "por": quem}, True)
    try:
        try:
            res = teste_executar(circ, cred)
        except Exception as ex:  # noqa: BLE001
            res = {"ok": False, "resumo": "sem conexão", "motivo": str(ex)[:300], "comando": "", "saida": "", "dur_ms": 0}
        links_teste_gravar(circ, res, quem, origem)
        x["res"] = {**res, "quando": agora(), "por": quem}
        return x["res"], False
    finally:
        with _testes_lk:
            _testes_andamento.pop(cid, None)
        x["ev"].set()


async def circuito_teste(req):
    """POST: roda o teste (body pode trazer 'config' do formulário, para testar antes de salvar). GET: último resultado."""
    with closing(conectar()) as c:
        r = c.execute("SELECT c.*, g.nome AS grupo_nome FROM circuitos c JOIN grupos g ON g.id=c.grupo_id WHERE c.id=?",
                      (req.path_params["id"],)).fetchone()
    if not r:
        return erro("Circuito não encontrado.", 404)
    circ = circ_dict(r)
    if req.method == "GET":
        return j({"ok": True, "regra": teste_regra(circ), "resultado": None if circ.get("teste_ok") is None else {
            "ok": bool(circ["teste_ok"]), "quando": circ["teste_quando"], "resumo": circ["teste_txt"], "motivo": circ["teste_motivo"],
            "saida": circ["teste_saida"], "por": circ["teste_por"], "comando": circ["teste_comando"]}})
    if (m := exigir_operador(req)):
        return erro(m, 403)
    d = await corpo(req)
    salvar_resultado = True
    if isinstance(d.get("config"), dict):  # "Testar agora" no formulário: usa o que está na tela, sem gravar o resultado
        cfgt = {**circ, **{k: v for k, v in d["config"].items() if k in ("vizinho", "teste_tipo", "teste_cmd", "teste_contem", "teste_nao_contem",
                                                                         "teste_resumo", "interface", "host", "porta", "fabricante")}}
        t, m = validar_teste(cfgt)
        if m:
            return erro(m)
        if cfgt.get("fabricante") not in FABRICANTES:
            return erro("Fabricante inválido.")
        circ = {**cfgt, **t, "teste_contem": json.loads(t["teste_contem"]), "teste_nao_contem": json.loads(t["teste_nao_contem"])}
        salvar_resultado = False
    if not circ.get("teste_tipo"):
        return erro("Este circuito não tem teste configurado. Edite o circuito e escolha o teste.")
    cmds = teste_comandos(circ)
    if (m := checar_comandos(circ["fabricante"], cmds)):
        return erro(m)
    if salvar_resultado:  # outra pessoa (ou o monitor) já está testando ou testou agora: reaproveita, sem pedir credencial
        rec = await run_in_threadpool(teste_reaproveitar, circ["id"])
        if rec:
            return j({"ok": True, "regra": teste_regra(circ), "resultado": rec, "reaproveitado": True})
    u, p, _ = api_credenciais(circ["fabricante"])
    cred, rede_u = None, None
    if not (u and p):  # sem conta de serviço no .env: usa a credencial de rede do analista
        if not d.get("rede_senha"):
            return j({"ok": False, "precisa_credencial": True, "erro": "Informe o seu usuário e senha de rede para testar."}, 401)
        m, cred, rede_u, _ = await credencial_rede(req, d)
        if m:
            return erro(m, 401)
    quem = req.state.usuario["usuario"]
    if not salvar_resultado:
        res = await run_in_threadpool(teste_executar, circ, cred)
        return j({"ok": True, "regra": teste_regra(circ), "resultado": {**res, "quando": agora(), "por": quem}})
    res, reuso = await run_in_threadpool(teste_unico, circ, cred, quem, "manual")
    if not reuso:
        auditar(req, "circuitos", "testou link", f"{circ['nome']} ({circ.get('grupo_nome', '')})",
                {"resultado": res["resumo"], "motivo": res["motivo"], "rede_usuario": rede_u}, resultado="ok" if res["ok"] else "falhou")
    return j({"ok": True, "regra": teste_regra(circ), "resultado": res, "reaproveitado": reuso})


def _norm_sql(v):  # busca sem acento e sem maiúscula (igual ao norm() do navegador)
    return "".join(ch for ch in unicodedata.normalize("NFD", str(v or "").lower()) if unicodedata.category(ch) != "Mn")


def _log_pagina(req, tabela, where_filtro, args_filtro, colunas_busca):
    """Paginação no servidor (100 por página): ?pagina=1&por=100&busca=... Filtros já montados por quem chama."""
    q = req.query_params
    try:
        por = max(10, min(int(q.get("por") or 100), 500))
        pagina = max(1, int(q.get("pagina") or 1))
    except ValueError:
        por, pagina = 100, 1
    conds, args = list(where_filtro), list(args_filtro)
    for t in _norm_sql(q.get("busca") or "").split():
        conds.append("pnorm(" + " || ' ' || ".join(f"COALESCE({c},'')" for c in colunas_busca) + ") LIKE ?")
        args.append(f"%{t}%")
    w = (" WHERE " + " AND ".join(conds)) if conds else ""
    with closing(conectar()) as c:
        c.create_function("pnorm", 1, _norm_sql, deterministic=True)
        filtrados = c.execute(f"SELECT COUNT(*) FROM {tabela}{w}", args).fetchone()[0]
        total = c.execute(f"SELECT COUNT(*) FROM {tabela}").fetchone()[0]
        paginas = max(1, -(-filtrados // por))
        pagina = min(pagina, paginas)
        rows = [dict(r) for r in c.execute(f"SELECT * FROM {tabela}{w} ORDER BY id DESC LIMIT ? OFFSET ?", args + [por, (pagina - 1) * por])]
    return {"ok": True, "itens": rows, "total": total, "filtrados": filtrados, "pagina": pagina, "paginas": paginas, "por": por}


def _filtro_datas(req, coluna):
    """?de=AAAA-MM-DD&ate=AAAA-MM-DD (dias inteiros, inclusive) -> (condições, argumentos)."""
    w, a = [], []
    q = req.query_params
    if re.fullmatch(r"\d{4}-\d{2}-\d{2}", q.get("de") or ""):
        w.append(f"{coluna} >= ?"); a.append(q["de"])
    if re.fullmatch(r"\d{4}-\d{2}-\d{2}", q.get("ate") or ""):
        w.append(f"{coluna} < ?"); a.append((datetime.strptime(q["ate"], "%Y-%m-%d") + timedelta(days=1)).strftime("%Y-%m-%d"))
    return w, a


async def historico(req):
    """Logs do Painel de Links. ?pagina=N (100 por página, com ?filtro= e ?busca=) ou o modo antigo ?limite=N&antes=<id>."""
    if "pagina" in req.query_params:
        f = req.query_params.get("filtro") or "todos"
        wf, af = ([], [])
        if f == "falhou":
            wf = ["resultado<>'ok'"]
        elif f in ("desligar", "religar"):
            wf, af = ["acao=?"], [f]
        wf, af = wf + _filtro_datas(req, "quando")[0], af + _filtro_datas(req, "quando")[1]
        if req.query_params.get("grupo"):
            wf.append("grupo=?"); af.append(req.query_params["grupo"])
        r = _log_pagina(req, "historico", wf, af, ["quando", "usuario", "rede_usuario", "circuito", "grupo", "motivo",
                                                   "CASE acao WHEN 'desligar' THEN 'desligou' ELSE 'religou' END", "resultado"])
        with closing(conectar()) as c:
            r["grupos"] = [x[0] for x in c.execute("SELECT DISTINCT grupo FROM historico WHERE grupo IS NOT NULL AND grupo<>'' ORDER BY grupo COLLATE NOCASE")]
        return j(r)
    try:
        lim = max(1, min(int(req.query_params.get("limite", 30)), 500))
        antes = int(req.query_params.get("antes") or 0)
    except ValueError:
        return erro("Parâmetros inválidos.")
    with closing(conectar()) as c:
        if antes:
            rows = [dict(r) for r in c.execute("SELECT * FROM historico WHERE id<? ORDER BY id DESC LIMIT ?", (antes, lim + 1))]
        else:
            rows = [dict(r) for r in c.execute("SELECT * FROM historico ORDER BY id DESC LIMIT ?", (lim + 1,))]
        total = c.execute("SELECT COUNT(*) FROM historico").fetchone()[0]
    return j({"ok": True, "itens": rows[:lim], "mais": len(rows) > lim, "total": total})


# ---------------------------------------------------------------- login e administração
def cookie_resp(data, tok=None, apagar=False):
    r = j(data)
    if tok:
        r.set_cookie(COOKIE, tok, max_age=politica("sessao_horas") * 3600, httponly=True, samesite="strict", path="/", secure=TLS_ATIVO)
    if apagar:
        r.delete_cookie(COOKIE, path="/")
    return r


def abrir_sessao(u, req=None):
    tok = secrets.token_urlsafe(32)
    ip = ip_cliente(req) if req is not None else ""
    agente = (req.headers.get("user-agent", "") if req is not None else "")[:300]
    with _db_lock, closing(conectar()) as c, c:
        c.execute("INSERT INTO sessoes(token_hash, usuario_id, usuario, perfil, origem, criada, expira, ultimo, ip, agente) VALUES(?,?,?,?,?,?,?,?,?,?)",
                  (tok_hash(tok), u.get("id"), u["usuario"], u["perfil"], u.get("origem", "local"), time.time(), time.time() + politica("sessao_horas") * 3600,
                   time.time(), ip, agente))
        if u.get("id"):
            c.execute("UPDATE usuarios SET ultimo_login=? WHERE id=?", (agora(), u["id"]))
    return tok


def total_usuarios():
    with closing(conectar()) as c:
        return c.execute("SELECT COUNT(*) FROM usuarios").fetchone()[0]


async def sessao(req):
    u = req.state.usuario
    return j({"ok": True, "logado": bool(u), "usuario": pub_usuario(u) if u else None,
              "setup": total_usuarios() == 0, "modo": "real", "tacacs": tacacs_ligado(),
              "tls": tls_resumo_sessao() if u and u["perfil"] == "admin" else {"ativo": TLS_ATIVO}})


def validar_usuario_campos(d, nova=True):
    usuario = (d.get("usuario") or "").strip()
    if nova and not re.fullmatch(r"[A-Za-z0-9._-]{3,40}", usuario):
        return "Usuário: 3 a 40 caracteres (letras, números, ponto, hífen ou _)."
    if d.get("perfil", "operador") not in PERFIS:
        return "Perfil inválido."
    if nova or d.get("senha"):
        return senha_fraca(d.get("senha", ""))
    return None


async def setup(req):
    d = await corpo(req)
    if total_usuarios():
        return erro("O administrador já foi criado. Entre com login e senha.", 409)
    d["perfil"] = "admin"
    if (m := validar_usuario_campos(d)):
        return erro(m)
    with _db_lock, closing(conectar()) as c, c:
        if c.execute("SELECT COUNT(*) FROM usuarios").fetchone()[0]:
            return erro("O administrador já foi criado.", 409)
        cur = c.execute("INSERT INTO usuarios(usuario, nome, senha_hash, perfil, criado) VALUES(?,?,?,?,?)",
                        (d["usuario"].strip(), (d.get("nome") or "").strip()[:80], hash_senha(d["senha"]), "admin", agora()))
    auditar(req, "acesso", "criou o primeiro administrador", d["usuario"].strip(), usuario=d["usuario"].strip(), origem="local")
    return cookie_resp({"ok": True}, tok=abrir_sessao({"id": cur.lastrowid, "usuario": d["usuario"].strip(), "perfil": "admin"}, req))



# ---------------------------------------------------------------- MFA (TOTP) obrigatório para usuários TACACS
# Contas locais (emergência) não usam MFA. O código é o padrão TOTP (RFC 6238): Google/Microsoft Authenticator, Authy...
MFA_LIGADO = os.environ.get("PHANTOM_MFA", "1").strip() != "0"
MFA_EMISSOR = os.environ.get("PHANTOM_MFA_EMISSOR", "Phantom").strip() or "Phantom"
MFA_PEND_SEG = 300          # o "meio login" (senha ok, falta o código) vale 5 minutos
MFA_PEND_ERROS = 5          # erros de código por meio login
_mfa_pend = {}              # token -> {"u", "segredo"(cadastro), "exp", "erros"}
_mfa_lock = threading.Lock()


def mfa_exigido(u):
    return MFA_LIGADO and (u or {}).get("origem") == "tacacs"


def _mfa_chave():
    k = os.environ.get("PHANTOM_MFA_CHAVE", "").strip()
    if k:
        return hashlib.sha256(k.encode()).digest()
    p = DATA / "mfa.chave"  # sem chave no .env: gera uma e guarda junto dos dados (fora do banco)
    if not p.exists():
        p.write_text(secrets.token_hex(32))
        try:
            os.chmod(p, 0o600)
        except OSError:
            pass
    return bytes.fromhex(p.read_text().strip())


def _mfa_cifra(txt):
    from cryptography.hazmat.primitives.ciphers.aead import AESGCM
    n = secrets.token_bytes(12)
    return "v1:" + base64.b64encode(n + AESGCM(_mfa_chave()).encrypt(n, txt.encode(), b"phantom-mfa")).decode()


def _mfa_decifra(blob):
    from cryptography.hazmat.primitives.ciphers.aead import AESGCM
    raw = base64.b64decode(blob.split(":", 1)[1])
    return AESGCM(_mfa_chave()).decrypt(raw[:12], raw[12:], b"phantom-mfa").decode()


def totp(segredo_b32, passo):
    k = base64.b32decode(segredo_b32 + "=" * (-len(segredo_b32) % 8), casefold=True)
    h = hmac.new(k, passo.to_bytes(8, "big"), hashlib.sha1).digest()
    o = h[-1] & 15
    return f"{(int.from_bytes(h[o:o + 4], 'big') & 0x7fffffff) % 1000000:06d}"


def totp_confere(segredo_b32, codigo, ultimo_passo=0):
    """Devolve o passo aceito (aceita ±30 s de diferença de relógio; o mesmo código não vale duas vezes) ou None."""
    codigo = re.sub(r"\D", "", codigo or "")
    if len(codigo) != 6:
        return None
    agora_p = int(time.time()) // 30
    for p in (agora_p, agora_p - 1, agora_p + 1):
        if p > (ultimo_passo or 0) and hmac.compare_digest(totp(segredo_b32, p), codigo):
            return p
    return None


def mfa_registro(usuario):
    with closing(conectar()) as c:
        r = c.execute("SELECT * FROM mfa WHERE usuario=?", (usuario.lower(),)).fetchone()
    return dict(r) if r else None


def mfa_qr_svg(uri):
    try:
        import qrcode
        import qrcode.image.svg
    except ImportError:
        return None
    img = qrcode.make(uri, image_factory=qrcode.image.svg.SvgPathImage, box_size=10, border=2)
    buf = io.BytesIO()
    img.save(buf)
    return buf.getvalue().decode()


def mfa_uri(usuario, segredo):
    from urllib.parse import quote
    return f"otpauth://totp/{quote(MFA_EMISSOR)}:{quote(usuario)}?secret={segredo}&issuer={quote(MFA_EMISSOR)}&algorithm=SHA1&digits=6&period=30"


def mfa_iniciar(u):
    """Senha ok: guarda o meio login e diz ao navegador se é cadastro (QR) ou só o código."""
    tok = secrets.token_urlsafe(32)
    reg = mfa_registro(u["usuario"])
    pend = {"u": u, "exp": time.time() + MFA_PEND_SEG, "erros": 0, "segredo": None}
    resp = {"ok": True, "mfa": "codigo", "pend": tok, "usuario": u["usuario"]}
    if not reg:
        seg = base64.b32encode(secrets.token_bytes(20)).decode().rstrip("=")
        pend["segredo"] = seg
        uri = mfa_uri(u["usuario"], seg)
        resp.update(mfa="cadastro", segredo=" ".join(seg[i:i + 4] for i in range(0, len(seg), 4)), qr=mfa_qr_svg(uri), uri=uri, emissor=MFA_EMISSOR)
    with _mfa_lock:
        for k in [k for k, v in _mfa_pend.items() if v["exp"] < time.time()]:
            _mfa_pend.pop(k, None)
        _mfa_pend[tok] = pend
    return resp


async def login_mfa(req):
    d = await corpo(req)
    with _mfa_lock:
        p = _mfa_pend.get(d.get("pend") or "")
    if not p or p["exp"] < time.time():
        return erro("O tempo para digitar o código acabou. Entre de novo com usuário e senha.", 401)
    u = p["u"]
    chave = "login:" + u["usuario"].lower()
    if bloqueado(chave):
        return erro(f"Muitas tentativas erradas. Aguarde {politica('login_bloqueio_min')} minuto(s).", 429)
    codigo = (d.get("codigo") or "").strip()
    if p["segredo"]:  # cadastro: confirma o primeiro código e grava
        passo = totp_confere(p["segredo"], codigo)
        if passo:
            with _db_lock, closing(conectar()) as c, c:
                c.execute("INSERT OR REPLACE INTO mfa(usuario, segredo, criado, ultimo_uso, ultimo_passo) VALUES(?,?,?,?,?)",
                          (u["usuario"].lower(), _mfa_cifra(p["segredo"]), agora(), agora(), passo))
            auditar(req, "acesso", "cadastrou o MFA", u["usuario"], usuario=u["usuario"], origem="tacacs")
    else:
        reg = mfa_registro(u["usuario"])
        if not reg:
            return erro("O MFA deste usuário foi resetado. Entre de novo com usuário e senha para cadastrar.", 401)
        passo = totp_confere(_mfa_decifra(reg["segredo"]), codigo, reg["ultimo_passo"])
        if passo:
            with _db_lock, closing(conectar()) as c, c:
                c.execute("UPDATE mfa SET ultimo_uso=?, ultimo_passo=? WHERE usuario=?", (agora(), passo, reg["usuario"]))
    if not passo:
        registra_falha(chave)
        p["erros"] += 1
        if p["erros"] >= MFA_PEND_ERROS:
            with _mfa_lock:
                _mfa_pend.pop(d.get("pend"), None)
        n = falha_seguida("mfa:" + u["usuario"].lower())
        auditar(req, "acesso", "código MFA errado" + (f" ({n} tentativas seguidas)" if n > 1 else ""), u["usuario"], None, resultado="falhou", usuario=u["usuario"], origem="tacacs",
                sev="aviso", avisar=bloqueado(chave) or n == LOGIN_AVISO_APOS + 1)
        return erro("Código incorreto. Confira o código no aplicativo (ele muda a cada 30 segundos)."
                    if p["erros"] < MFA_PEND_ERROS else "Muitos códigos errados. Entre de novo com usuário e senha.", 401)
    with _mfa_lock:
        _mfa_pend.pop(d.get("pend"), None)
    limpa_falha(chave)
    limpa_falha("ip:" + (req.client.host if req.client else "?"))
    _seguidas.pop("login:" + u["usuario"].lower(), None)
    _seguidas.pop("mfa:" + u["usuario"].lower(), None)
    auditar(req, "acesso", "entrou", f"perfil {u['perfil']} · MFA", usuario=u["usuario"], origem="tacacs")
    return cookie_resp({"ok": True, "usuario": pub_usuario(u)}, tok=abrir_sessao(u, req))


async def meu_mfa(req):
    u = req.state.usuario
    if u.get("origem") != "tacacs":
        return j({"ok": True, "usa": False})
    reg = mfa_registro(u["usuario"])
    return j({"ok": True, "usa": MFA_LIGADO, "criado": reg and reg["criado"], "ultimo_uso": reg and reg["ultimo_uso"]})


async def meu_mfa_trocar(req):
    """Trocar de celular: confirma com o código atual, apaga o cadastro e encerra as sessões; no próximo login aparece o QR.
    Sem o celular antigo: um administrador reseta (não há códigos de recuperação)."""
    u = req.state.usuario
    if u.get("origem") != "tacacs":
        return erro("Só usuários de rede (TACACS) usam MFA.")
    d = await corpo(req)
    reg = mfa_registro(u["usuario"])
    chave = "reauth:" + u["usuario"].lower()
    if bloqueado(chave):
        return erro("Muitas tentativas erradas. Aguarde alguns minutos.", 429)
    if reg and not totp_confere(_mfa_decifra(reg["segredo"]), d.get("codigo"), reg["ultimo_passo"]):
        registra_falha(chave)
        return erro("Código incorreto.", 401)
    limpa_falha(chave)
    with _db_lock, closing(conectar()) as c, c:
        c.execute("DELETE FROM mfa WHERE usuario=?", (u["usuario"].lower(),))
        c.execute("DELETE FROM sessoes WHERE origem='tacacs' AND lower(usuario)=?", (u["usuario"].lower(),))
    auditar(req, "acesso", "trocou o autenticador (MFA)", u["usuario"])
    return cookie_resp({"ok": True}, apagar=True)


async def mfa_lista(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    with closing(conectar()) as c:
        rows = [dict(r) for r in c.execute("SELECT usuario, criado, ultimo_uso FROM mfa ORDER BY usuario")]
    return j({"ok": True, "ligado": MFA_LIGADO, "usuarios": rows, "qr": mfa_qr_svg("teste") is not None})


async def mfa_resetar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    alvo = (req.path_params["usuario"] or "").lower()
    eu = req.state.usuario
    if eu.get("origem") == "tacacs" and eu["usuario"].lower() == alvo:
        return erro("Você não pode resetar o seu próprio MFA aqui: peça a outro administrador (ou use Meu autenticador).", 403)
    if (m := await checar_senha(req, d.get("senha", ""))):
        return erro(m, 401)
    with _db_lock, closing(conectar()) as c, c:
        n = c.execute("DELETE FROM mfa WHERE usuario=?", (alvo,)).rowcount
        c.execute("DELETE FROM sessoes WHERE origem='tacacs' AND lower(usuario)=?", (alvo,))
    if not n:
        return erro("Esse usuário não tem MFA cadastrado.", 404)
    auditar(req, "usuarios", "resetou o MFA", alvo, sev="aviso")
    return j({"ok": True})


def mfa_resetar_cli(usuario):
    """Último recurso, direto no servidor: python app.py --resetar-mfa USUARIO (no remoto: iniciar.py --resetar-mfa USUARIO)."""
    try:
        with _db_lock, closing(conectar()) as c, c:
            n = c.execute("DELETE FROM mfa WHERE usuario=?", (usuario.lower(),)).rowcount
            c.execute("DELETE FROM sessoes WHERE origem='tacacs' AND lower(usuario)=?", (usuario.lower(),))
    except sqlite3.OperationalError:
        n = 0
    print(f"MFA de {usuario} resetado: no próximo login aparece o QR Code." if n else f"{usuario} não tinha MFA cadastrado.")
    return 0


async def login(req):
    d = await corpo(req)
    usuario = (d.get("usuario") or "").strip()
    ip = req.client.host if req.client else "?"
    chaves = ("login:" + usuario.lower(), "ip:" + ip)
    if any(bloqueado(k) for k in chaves):
        auditar(req, "acesso", "login bloqueado (muitas tentativas)", usuario, resultado="falhou", usuario=usuario or "?", sev="aviso", avisar=False)
        return erro(f"Muitas tentativas erradas. Aguarde {politica('login_bloqueio_min')} minuto(s).", 429)
    senha = d.get("senha", "")
    with closing(conectar()) as c:
        u = c.execute("SELECT * FROM usuarios WHERE usuario=?", (usuario,)).fetchone()
    u = dict(u) if u else None
    conf = cfg()
    if u:  # conta local (emergência)
        ok = confere_senha(senha, u["senha_hash"])
    elif tacacs_ligado(conf) and usuario:
        r = await run_in_threadpool(tacacs_autenticar, usuario, senha, ip, conf, True)
        if r["ok"] is None:
            auditar(req, "acesso", "login falhou (TACACS sem resposta)", usuario, {"erro": r["erro"]}, resultado="falhou", usuario=usuario, origem="tacacs", sev="erro")
            return erro(r["erro"] + " — use um usuário local se precisar entrar agora.", 503)
        ok = r["ok"]
        if ok:  # sem conta no Phantom: a sessão leva login e perfil do ISE
            u = {"id": None, "usuario": usuario, "nome": "", "perfil": perfil_tacacs(r), "ativo": 1, "origem": "tacacs",
                 "criado": None, "ultimo_login": None}
    else:
        ok = False
    if not ok or not u["ativo"]:
        for k in chaves:
            registra_falha(k)
        n = falha_seguida("login:" + (usuario.lower() or ip))
        bloqueou = any(bloqueado(k) for k in chaves)
        auditar(req, "acesso", ("login falhou" if not ok else "login recusado (usuário desativado)") + (f" ({n} tentativas seguidas)" if n > 1 else "")
                + (" e foi bloqueado" if bloqueou else ""), usuario, None, resultado="falhou", usuario=usuario or "?",
                origem=(u or {}).get("origem") or ("tacacs" if tacacs_ligado(conf) else "local"), sev="aviso",
                avisar=bloqueou or n == LOGIN_AVISO_APOS + 1)
        return erro("Usuário ou senha incorretos." if not ok else "Usuário desativado.", 401)
    if mfa_exigido(u):  # senha ok no ISE: falta o código do autenticador (a falha da senha já foi limpa só no fim)
        auditar(req, "acesso", "senha ok, aguardando MFA", usuario, usuario=usuario, origem="tacacs")
        return j(mfa_iniciar(u))
    for k in chaves:
        limpa_falha(k)
    _seguidas.pop("login:" + usuario.lower(), None)
    auditar(req, "acesso", "entrou", f"perfil {u['perfil']}", usuario=u["usuario"], origem=u.get("origem", "local"))
    return cookie_resp({"ok": True, "usuario": pub_usuario(u)}, tok=abrir_sessao(u, req))


async def logout(req):
    tok = req.cookies.get(COOKIE)
    u = usuario_da_sessao(tok)
    if u:
        auditar(req, "acesso", "saiu", "", usuario=u["usuario"], origem=u.get("origem", "local"))
    if tok:
        with _db_lock, closing(conectar()) as c, c:
            c.execute("DELETE FROM sessoes WHERE token_hash=?", (tok_hash(tok),))
    return cookie_resp({"ok": True}, apagar=True)


async def minha_senha(req):
    d = await corpo(req)
    u = req.state.usuario
    if u.get("origem") == "tacacs":
        return erro("Seu usuário é de rede (TACACS): a senha é trocada no AD/ISE, não no Phantom.")
    if not confere_senha(d.get("atual", ""), u["senha_hash"]):
        return erro("Senha atual incorreta.", 401)
    if (m := senha_fraca(d.get("nova", ""))):
        return erro(m)
    with _db_lock, closing(conectar()) as c, c:
        c.execute("UPDATE usuarios SET senha_hash=? WHERE id=?", (hash_senha(d["nova"]), u["id"]))
        c.execute("DELETE FROM sessoes WHERE usuario_id=? AND token_hash<>?", (u["id"], tok_hash(req.cookies.get(COOKIE, ""))))
    auditar(req, "usuarios", "trocou a própria senha", u["usuario"])
    return j({"ok": True})


def so_admin(req):
    return None if pode(req, "admin") else "Só administradores acessam a Administração."


def admins_ativos(c, exceto=None):
    return c.execute("SELECT COUNT(*) FROM usuarios WHERE perfil='admin' AND ativo=1 AND id<>?", (exceto or 0,)).fetchone()[0]


async def usuarios_listar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    with closing(conectar()) as c:
        rows = [pub_usuario(dict(r)) for r in c.execute("SELECT * FROM usuarios WHERE origem='local' ORDER BY usuario COLLATE NOCASE")]
    return j({"ok": True, "usuarios": rows, "eu": req.state.usuario["id"]})


async def usuario_criar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    origem = "local"
    if (m := validar_usuario_campos(d)):
        return erro(m)
    try:
        with _db_lock, closing(conectar()) as c, c:
            c.execute("INSERT INTO usuarios(usuario, nome, senha_hash, perfil, ativo, criado, origem) VALUES(?,?,?,?,?,?,?)",
                      (d["usuario"].strip(), (d.get("nome") or "").strip()[:80],
                       hash_senha(d["senha"]) if origem == "local" else "tacacs$" + secrets.token_hex(8),
                       d.get("perfil", "operador"), 1 if d.get("ativo", True) else 0, agora(), origem))
    except sqlite3.IntegrityError:
        return erro("Já existe um usuário com esse login.")
    auditar(req, "usuarios", "criou usuário local", d["usuario"].strip(), {"perfil": d.get("perfil", "operador"), "nome": d.get("nome", "")})
    return j({"ok": True})


async def usuario_alterar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    uid = req.path_params["id"]
    if (m := validar_usuario_campos(d, nova=False)):
        return erro(m)
    ativo = 1 if d.get("ativo", True) else 0
    with _db_lock, closing(conectar()) as c, c:
        alvo = c.execute("SELECT * FROM usuarios WHERE id=?", (uid,)).fetchone()
        if not alvo:
            return erro("Usuário não encontrado.", 404)
        vira_nao_admin = alvo["perfil"] == "admin" and (d.get("perfil") != "admin" or not ativo)
        if vira_nao_admin and not admins_ativos(c, exceto=uid):
            return erro("Precisa sobrar pelo menos um administrador ativo.")
        c.execute("UPDATE usuarios SET nome=?, perfil=?, ativo=? WHERE id=?", ((d.get("nome") or "").strip()[:80], d["perfil"], ativo, uid))
        if d.get("senha") and alvo["origem"] == "tacacs":
            return erro("Usuário de rede (TACACS): a senha é trocada no AD/ISE.")
        if d.get("senha"):
            c.execute("UPDATE usuarios SET senha_hash=? WHERE id=?", (hash_senha(d["senha"]), uid))
        if d.get("senha") or not ativo:
            c.execute("DELETE FROM sessoes WHERE usuario_id=? AND token_hash<>?", (uid, tok_hash(req.cookies.get(COOKIE, ""))))
    dif = diferencas(dict(alvo), {"nome": (d.get("nome") or "").strip()[:80], "perfil": d["perfil"], "ativo": ativo})
    if d.get("senha"):
        dif["senha"] = "trocada"
    if dif:
        auditar(req, "usuarios", "editou usuário local", alvo["usuario"], dif)
    return j({"ok": True})


async def usuario_apagar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    uid = req.path_params["id"]
    if uid == req.state.usuario["id"]:
        return erro("Você não pode apagar o seu próprio usuário.")
    d = await corpo(req)
    if (m := await checar_senha(req, d.get("senha") or req.headers.get("x-phantom-senha", ""))):
        return erro(m, 401)
    with _db_lock, closing(conectar()) as c, c:
        alvo = c.execute("SELECT * FROM usuarios WHERE id=?", (uid,)).fetchone()
        if alvo and alvo["perfil"] == "admin" and not admins_ativos(c, exceto=uid):
            return erro("Precisa sobrar pelo menos um administrador ativo.")
        c.execute("DELETE FROM usuarios WHERE id=?", (uid,))
    if alvo:
        auditar(req, "usuarios", "apagou usuário local", alvo["usuario"], {"perfil": alvo["perfil"]}, sev="nota")
    return j({"ok": True})


async def auth_config(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    c = cfg()
    return j({"ok": True, "config": {**c, "tacacs_servidores": json.loads(c["tacacs_servidores"])},
              "chave_definida": bool(tacacs_chave()), "ligado": tacacs_ligado(c), "modo": "real"})


async def auth_config_salvar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    servs = [str(s).strip() for s in (d.get("tacacs_servidores") or []) if str(s).strip()][:2]
    for s in servs:
        if not re.fullmatch(r"[A-Za-z0-9.\-_]{1,253}(:\d{1,5})?", s):
            return erro(f"Servidor inválido: {s} (use IP ou nome, com :porta opcional)")
    if d.get("tacacs_tipo") not in ("ascii", "pap"):
        return erro("Tipo de autenticação inválido.")
    try:
        timeout = str(max(1, min(30, int(d.get("tacacs_timeout") or 5))))
    except ValueError:
        return erro("Timeout inválido.")
    ativo = "1" if d.get("tacacs_ativo") else "0"
    if ativo == "1" and not servs:
        return erro("Cadastre pelo menos o servidor primário para ligar.")
    antes = cfg()
    novos = {"tacacs_servidores": json.dumps(servs), "tacacs_ativo": ativo, "tacacs_tipo": d["tacacs_tipo"], "tacacs_timeout": timeout}
    cfg_salvar(novos)
    if dif := diferencas(antes, novos):
        auditar(req, "autenticacao", "alterou a autenticação TACACS", "", dif, sev="nota")
    return j({"ok": True, "ligado": tacacs_ligado()})


async def auth_testar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    if not tacacs_chave():
        return erro("PHANTOM_TACACS_CHAVE não está no .env (faça o Rebuild depois de definir).")
    c = cfg()
    if not json.loads(c["tacacs_servidores"]):
        return erro("Salve pelo menos um servidor antes de testar.")
    r = await run_in_threadpool(tacacs_autenticar, (d.get("usuario") or "").strip(), d.get("senha") or "", ip_cliente(req), c, True)
    if r.get("ok"):
        r["perfil_resultante"] = perfil_tacacs(r)
    return j({"ok": True, "resultado": r})


# ---------------------------------------------------------------- backup
BACKUP_DIR = DATA / "backups"
BACKUP_DIR.mkdir(parents=True, exist_ok=True)
BACKUP_HORA = int(os.environ.get("PHANTOM_BACKUP_HORA", "3"))        # backup automático diário (hora local)
BACKUP_MANTER = int(os.environ.get("PHANTOM_BACKUP_MANTER", "14"))   # quantos automáticos guardar
FORMATO_BACKUP = 1
TABELAS_BACKUP = {  # tabela -> colunas (ordem fixa = formato estável)
    "webhooks": ["id", "nome", "url", "formato", "eventos", "ativo", "criado"],
    "grupos": ["id", "nome", "site", "modo", "ordem", "localidade_id"],
    "localidades": ["id", "codigo", "nome", "cidade", "uf", "pais", "lat", "lon", "criado"],
    "circuitos": ["id", "grupo_id", "nome", "operadora", "designacao", "velocidade", "fabricante", "host", "porta",
                  "equipamento", "interface", "papel", "ligado", "cmds_desligar", "cmds_religar", "criado", "alterado", "site", "tipo",
                  "vizinho", "teste_tipo", "teste_cmd", "teste_contem", "teste_nao_contem", "teste_resumo"],
    "catalogo": ["id", "fabricante", "cmd"],
    "catalogo_oculto": ["fabricante", "cmd"],
    "dns_servidores": ["id", "nome", "host", "criado"],
    "syslog_regras": ["id", "nome", "fabricante", "padrao", "sev", "alerta", "ativo", "fabrica", "criado", "alterado", "modo", "condicoes", "extrair",
                      "horario", "categoria_id"],
    "syslog_categorias": ["id", "nome", "cor", "ordem", "criado"],
    "sites": ["id", "nome"],
    "operadoras": ["id", "nome"],
    "tipos": ["id", "nome"],
    "api_rotas": ["id", "slug", "nome", "descricao", "fabricante", "comandos", "variaveis", "ativo", "chamadas", "ultima_chamada", "criado", "alterado", "hosts", "host_livre", "opcoes"],
    "api_tokens": ["id", "nome", "token_hash", "prefixo", "criado", "criado_por", "ultimo_uso", "ultimo_ip", "usos", "ativo"],
    "f5_devices": ["id", "nome", "host", "site", "obs", "criado"],
    "f5_mudancas": ["id", "device_id", "nome", "itens", "status", "criado", "criado_por", "aplicado", "aplicado_por", "resultado", "sincronizado", "sincronizado_por"],
    "config": ["chave", "valor"],
    "usuarios": ["id", "usuario", "nome", "senha_hash", "perfil", "ativo", "criado", "ultimo_login", "origem"],
    "historico": ["id", "quando", "usuario", "circuito_id", "circuito", "grupo", "acao", "motivo", "resultado", "simulado",
                  "saida", "rede_usuario"],
    "auditoria": ["id", "quando", "usuario", "origem", "ip", "categoria", "acao", "alvo", "detalhe", "resultado"],
}
_backup_lock = threading.Lock()


def _soma(conteudo):
    return hashlib.sha256(json.dumps(conteudo, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()).hexdigest()


def montar_backup(historico=True, usuarios=True, origem="manual", autor=""):
    conteudo = {}
    with closing(conectar()) as c:
        for tab, cols in TABELAS_BACKUP.items():
            if (tab in ("historico", "auditoria") and not historico) or (tab == "usuarios" and not usuarios):
                continue
            where = " WHERE origem='local'" if tab == "usuarios" else ""
            conteudo[tab] = [dict(zip(cols, r)) for r in c.execute(f"SELECT {','.join(cols)} FROM {tab}{where} ORDER BY 1")]
    return {"phantom_backup": FORMATO_BACKUP, "gerado": agora(), "origem": origem, "autor": autor,
            "modo": "real", "conteudo": conteudo, "sha256": _soma(conteudo)}


def resumo_backup(b):
    c = b.get("conteudo", {})
    return {"gerado": b.get("gerado"), "origem": b.get("origem"), "autor": b.get("autor"),
            **{tab: len(c[tab]) for tab in TABELAS_BACKUP if tab in c}, "tem_auditoria": "auditoria" in c,
            "tem_usuarios": "usuarios" in c, "tem_historico": "historico" in c}


def validar_backup(b):
    """Retorna mensagem de erro ou None."""
    if not isinstance(b, dict) or b.get("phantom_backup") != FORMATO_BACKUP or not isinstance(b.get("conteudo"), dict):
        return "Arquivo não é um backup do Phantom (ou é de uma versão que esta não conhece)."
    if b.get("sha256") != _soma(b["conteudo"]):
        return "O arquivo foi alterado ou está corrompido (soma de verificação não confere)."
    c = b["conteudo"]
    for tab in ("grupos", "circuitos", "catalogo", "config"):
        if not isinstance(c.get(tab), list):
            return f"Backup incompleto: falta '{tab}'."
    for tab, linhas in c.items():
        if tab not in TABELAS_BACKUP or not isinstance(linhas, list):
            return f"Parte desconhecida no backup: {tab}"
        for l in linhas:
            if not isinstance(l, dict) or set(l) - set(TABELAS_BACKUP[tab]):
                return f"Registro inválido em '{tab}'."
    grupos = {g["id"] for g in c["grupos"]}
    if any(x.get("grupo_id") not in grupos for x in c["circuitos"]):
        return "Backup inconsistente: circuito apontando para grupo que não existe."
    if any(x.get("fabricante") not in FABRICANTES for x in c["circuitos"]):
        return "Backup tem circuito com fabricante que esta versão não aceita (só Cisco e Juniper)."
    if "usuarios" in c and not any(u.get("perfil") == "admin" and u.get("ativo") for u in c["usuarios"]):
        return "O backup não tem nenhum administrador local ativo — restaurar assim deixaria o Phantom sem acesso de emergência."
    return None


def salvar_backup_arquivo(b, prefixo):
    nome = f"{prefixo}-{b['gerado'].replace(' ', '_').replace(':', '')}-{secrets.token_hex(2)}.json"
    (BACKUP_DIR / nome).write_text(json.dumps(b, ensure_ascii=False), encoding="utf-8")
    return nome


def rotacionar():
    autos = sorted(BACKUP_DIR.glob("auto-*.json"))
    for f in autos[:-BACKUP_MANTER] if BACKUP_MANTER > 0 else []:
        f.unlink(missing_ok=True)
    antes = sorted(BACKUP_DIR.glob("pre-restauracao-*.json"))
    for f in antes[:-5]:
        f.unlink(missing_ok=True)


def backup_automatico():
    with _backup_lock:
        b = montar_backup(origem="automático")
        nome = salvar_backup_arquivo(b, "auto")
        rotacionar()
    auditar(None, "backup", "backup automático gerado", nome)
    if cfg()["sftp_ativo"] == "1":
        sftp_enviar(nome, usuario="sistema")
    return nome


def agendador_backup():
    """Um backup por dia na hora BACKUP_HORA (local). Se o container ficou desligado, faz ao subir."""
    batida("backup-diario")
    time.sleep(20)
    while True:
        batida("backup-diario")
        try:
            hoje = datetime.now(FUSO).strftime("%Y-%m-%d")
            ja = any(f.name.startswith(f"auto-{hoje}") for f in BACKUP_DIR.glob("auto-*.json"))
            if not ja and datetime.now(FUSO).hour >= BACKUP_HORA:
                backup_automatico()
        except Exception as ex:
            print("backup automático falhou:", ex, flush=True)
            auditar(None, "backup", "backup automático falhou", "", {"erro": str(ex)[:300]}, resultado="falhou", sev="erro")
        try:
            tls_verificar_vencimento()
        except Exception as ex:
            print("verificação do certificado falhou:", ex, flush=True)
        time.sleep(600)


def restaurar(b):
    c = b["conteudo"]
    with _db_lock, closing(conectar()) as con:
        con.execute("PRAGMA foreign_keys=OFF")
        try:
            con.execute("BEGIN")
            con.execute("DELETE FROM circuitos")
            con.execute("DELETE FROM grupos")
            con.execute("DELETE FROM catalogo")
            if "catalogo_oculto" in c:
                con.execute("DELETE FROM catalogo_oculto")
            if "dns_servidores" in c:
                con.execute("DELETE FROM dns_servidores")
            con.execute("DELETE FROM config")
            con.execute("DELETE FROM sites")
            con.execute("DELETE FROM operadoras")
            con.execute("DELETE FROM tipos")
            for tab in ("api_rotas", "api_tokens", "f5_devices", "f5_mudancas", "syslog_regras", "syslog_categorias", "webhooks", "localidades"):
                if tab in c:
                    con.execute(f"DELETE FROM {tab}")
            if "historico" in c:
                con.execute("DELETE FROM historico")
            if "auditoria" in c:
                con.execute("DELETE FROM auditoria")
            if "usuarios" in c:
                con.execute("DELETE FROM usuarios WHERE origem='local'")
                con.execute("DELETE FROM sessoes WHERE origem='local'")
            for tab, cols in TABELAS_BACKUP.items():
                for linha in c.get(tab, []):
                    ks = [k for k in cols if k in linha]
                    con.execute(f"INSERT INTO {tab}({','.join(ks)}) VALUES({','.join('?' * len(ks))})", [linha[k] for k in ks])
            con.execute("INSERT OR IGNORE INTO sites(nome) SELECT DISTINCT TRIM(site) FROM circuitos WHERE TRIM(COALESCE(site,''))<>''")
            con.execute("INSERT OR IGNORE INTO operadoras(nome) SELECT DISTINCT TRIM(operadora) FROM circuitos WHERE TRIM(COALESCE(operadora,''))<>''")
            con.execute("INSERT OR IGNORE INTO tipos(nome) SELECT DISTINCT TRIM(tipo) FROM circuitos WHERE TRIM(COALESCE(tipo,''))<>''")
            if not con.execute("SELECT 1 FROM tipos").fetchone():
                con.executemany("INSERT INTO tipos(nome) VALUES(?)", [("Internet",), ("L2L",), ("DWDM",)])
            con.execute(f"DELETE FROM config WHERE chave NOT IN ({','.join('?' * len(CFG_PADRAO))})", list(CFG_PADRAO))
            con.execute("COMMIT")
        except Exception:
            con.execute("ROLLBACK")
            raise
        finally:
            con.execute("PRAGMA foreign_keys=ON")


def nome_backup_ok(nome):
    return bool(re.fullmatch(r"(auto|manual|pre-restauracao)-[0-9_\-]+-[0-9a-f]{4}\.json", nome or "")) and (BACKUP_DIR / nome).is_file()


async def backup_baixar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    q = req.query_params
    b = montar_backup(historico=q.get("historico", "1") == "1", usuarios=q.get("usuarios", "1") == "1",
                      origem="manual", autor=req.state.usuario["usuario"])
    nome = f"phantom-backup-{b['gerado'][:16].replace(' ', '-').replace(':', '')}.json"
    auditar(req, "backup", "baixou backup", nome, {"logs": "historico" in b["conteudo"], "usuarios": "usuarios" in b["conteudo"]})
    return Response(json.dumps(b, ensure_ascii=False, indent=1), media_type="application/json",
                    headers={"Content-Disposition": f'attachment; filename="{nome}"', "Cache-Control": "no-store"})


async def backup_lista(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    itens = []
    for f in sorted(BACKUP_DIR.glob("*.json"), reverse=True):
        try:
            b = json.loads(f.read_text(encoding="utf-8"))
            itens.append({"nome": f.name, "bytes": f.stat().st_size, **resumo_backup(b)})
        except Exception:
            itens.append({"nome": f.name, "bytes": f.stat().st_size, "erro": "ilegível"})
    return j({"ok": True, "itens": itens, "hora": BACKUP_HORA, "manter": BACKUP_MANTER})


async def backup_agora(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    with _backup_lock:
        b = montar_backup(origem="manual (guardado)", autor=req.state.usuario["usuario"])
        nome = salvar_backup_arquivo(b, "manual")
    auditar(req, "backup", "guardou backup no Phantom", nome)
    envio = None
    if cfg()["sftp_ativo"] == "1":
        ok, msg = await run_in_threadpool(sftp_enviar, nome, req)
        envio = {"ok": ok, "msg": msg}
    return j({"ok": True, "nome": nome, "sftp": envio})


async def backup_arquivo(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    nome = req.path_params["nome"]
    if not nome_backup_ok(nome):
        return erro("Backup não encontrado.", 404)
    return FileResponse(BACKUP_DIR / nome, media_type="application/json", filename=f"phantom-{nome}")


async def backup_apagar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    nome = req.path_params["nome"]
    if not nome_backup_ok(nome):
        return erro("Backup não encontrado.", 404)
    (BACKUP_DIR / nome).unlink(missing_ok=True)
    auditar(req, "backup", "apagou backup guardado", nome, sev="nota")
    return j({"ok": True})


async def _ler_backup_do_pedido(d):
    if d.get("nome"):
        if not nome_backup_ok(d["nome"]):
            return None, "Backup guardado não encontrado."
        try:
            return json.loads((BACKUP_DIR / d["nome"]).read_text(encoding="utf-8")), None
        except Exception:
            return None, "Backup guardado ilegível."
    return d.get("backup"), None


async def backup_previa(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    b, m = await _ler_backup_do_pedido(d)
    if m:
        return erro(m)
    if (m := validar_backup(b)):
        return erro(m)
    return j({"ok": True, "resumo": resumo_backup(b), "atual": resumo_backup(montar_backup())})


async def backup_restaurar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    if (m := await checar_senha(req, d.get("senha", ""))):
        return erro(m, 401)
    b, m = await _ler_backup_do_pedido(d)
    if m:
        return erro(m)
    if (m := validar_backup(b)):
        return erro(m)
    with _backup_lock:
        antes = salvar_backup_arquivo(montar_backup(origem="antes de restaurar", autor=req.state.usuario["usuario"]), "pre-restauracao")
        try:
            await run_in_threadpool(restaurar, b)
        except Exception as ex:
            auditar(req, "backup", "falhou ao restaurar backup", d.get("nome") or b.get("gerado", ""), {"erro": type(ex).__name__}, resultado="falhou", sev="erro")
            return erro(f"Falhou ao restaurar ({type(ex).__name__}). Nada foi alterado.", 500)
        rotacionar()
    acl_estado(forcar=True)
    acl_aviso = ""
    if not acl_permite(ip_cliente(req)):
        cfg_salvar({"acl_ativo": "0"})
        acl_estado(forcar=True)
        acl_aviso = "O backup trouxe um controle de acesso que bloquearia o seu IP: ele foi restaurado DESLIGADO. Confira em Administração › Controle de acesso."
    auditar(req, "backup", "restaurou backup", d.get("nome") or f"arquivo de {b.get('gerado', '?')}",
            {**resumo_backup(b), "copia_anterior": antes}, sev="aviso")
    sai = "usuarios" in b["conteudo"] and req.state.usuario.get("origem") == "local"
    return j({"ok": True, "copia_anterior": antes, "relogar": sai, "resumo": resumo_backup(b), "aviso": acl_aviso})


# ---------------------------------------------------------------- telas de integração e log do sistema
CATEG_ROTULO = {"acesso": "Acesso", "circuitos": "Circuitos", "usuarios": "Usuários", "autenticacao": "Autenticação", "backup": "Backup",
                "integracoes": "Integrações", "certificado": "Certificado", "seguranca": "Segurança", "api": "APIs", "f5": "F5", "dns": "DNS"}


async def auditoria_lista(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    if "pagina" in req.query_params:
        f = req.query_params.get("filtro") or "todos"
        wf, af = ([], [])
        if f == "falhou":
            wf = ["resultado<>'ok'"]
        elif f != "todos":
            wf, af = ["categoria=?"], [f]
        rot = " ".join(f"WHEN '{k}' THEN '{v}'" for k, v in CATEG_ROTULO.items())
        return j(_log_pagina(req, "auditoria", wf, af, ["quando", "usuario", "origem", "ip", f"CASE categoria {rot} ELSE categoria END", "acao", "alvo", "detalhe"]))
    try:
        lim = max(1, min(int(req.query_params.get("limite", 200)), 500))
        antes = int(req.query_params.get("antes") or 0)
    except ValueError:
        return erro("Parâmetros inválidos.")
    with closing(conectar()) as c:
        q = "SELECT * FROM auditoria" + (" WHERE id<?" if antes else "") + " ORDER BY id DESC LIMIT ?"
        rows = [dict(r) for r in c.execute(q, (antes, lim + 1) if antes else (lim + 1,))]
        total = c.execute("SELECT COUNT(*) FROM auditoria").fetchone()[0]
    return j({"ok": True, "itens": rows[:lim], "mais": len(rows) > lim, "total": total})


def _cfg_pub(prefixo):
    c = cfg()
    return {k: v for k, v in c.items() if k.startswith(prefixo)}


async def syslog_config(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    return j({"ok": True, "config": _cfg_pub("syslog_"), "estado": {**_syslog_estado, "na_fila": _fila_syslog.qsize()}})


async def syslog_config_salvar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    host = str(d.get("syslog_host") or "").strip()
    if host and not re.fullmatch(r"[A-Za-z0-9.\-_:]{1,253}", host):
        return erro("Servidor inválido (IP ou nome).")
    if d.get("syslog_protocolo") not in ("udp", "tcp", "tls") or d.get("syslog_formato") not in ("5424", "3164"):
        return erro("Protocolo ou formato inválido.")
    if d.get("syslog_facility") not in FACILITIES:
        return erro("Facility inválida.")
    try:
        porta = int(d.get("syslog_porta") or (6514 if d["syslog_protocolo"] == "tls" else 514))
        assert 1 <= porta <= 65535
    except Exception:
        return erro("Porta inválida.")
    novos = {"syslog_ativo": "1" if d.get("syslog_ativo") else "0", "syslog_host": host, "syslog_porta": str(porta),
             "syslog_protocolo": d["syslog_protocolo"], "syslog_formato": d["syslog_formato"], "syslog_facility": d["syslog_facility"],
             "syslog_comutacao": "1" if d.get("syslog_comutacao") else "0", "syslog_sistema": "1" if d.get("syslog_sistema") else "0",
             "syslog_tls_verificar": "1" if d.get("syslog_tls_verificar", True) else "0"}
    if novos["syslog_ativo"] == "1" and not host:
        return erro("Informe o servidor syslog para ligar.")
    antes = cfg()
    cfg_salvar(novos)
    if dif := diferencas(antes, novos):
        auditar(req, "integracoes", "alterou o syslog", host, dif, sev="nota")
    return j({"ok": True})


async def syslog_testar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    c = cfg()
    if not c["syslog_host"]:
        return erro("Salve o servidor syslog antes de testar.")
    msg = montar_syslog(c, "teste", "info", f"mensagem de teste do Phantom enviada por {req.state.usuario['usuario']}",
                        {"usuario": req.state.usuario["usuario"], "ip": ip_cliente(req)})
    try:
        await run_in_threadpool(syslog_enviar_agora, msg, c)
    except Exception as ex:
        return erro(f"Não consegui enviar: {type(ex).__name__}: {str(ex)[:160]}", 502)
    aviso = " (UDP não confirma entrega: confira no servidor)" if c["syslog_protocolo"] == "udp" else ""
    return j({"ok": True, "msg": f"Enviado para {c['syslog_host']}:{c['syslog_porta']}/{c['syslog_protocolo'].upper()}{aviso}.", "linha": msg})


async def sftp_config(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    c = _cfg_pub("sftp_")
    c["sftp_ultimo"] = json.loads(c.get("sftp_ultimo") or "{}")
    return j({"ok": True, "config": c, "senha_definida": bool(os.environ.get("PHANTOM_SFTP_SENHA")),
              "chave_presente": os.path.isfile(SFTP_CHAVE_ARQ)})


async def sftp_config_salvar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    host = str(d.get("sftp_host") or "").strip()
    if host and not re.fullmatch(r"[A-Za-z0-9.\-_:]{1,253}", host):
        return erro("Servidor inválido (IP ou nome).")
    usuario = str(d.get("sftp_usuario") or "").strip()
    pasta = str(d.get("sftp_pasta") or "").strip() or "."
    if len(pasta) > 200 or ".." in pasta.split("/"):
        return erro("Pasta inválida.")
    if d.get("sftp_auth") not in ("senha", "chave"):
        return erro("Tipo de autenticação inválido.")
    try:
        porta = int(d.get("sftp_porta") or 22)
        manter = max(0, min(365, int(d.get("sftp_manter") or 0)))
        assert 1 <= porta <= 65535
    except Exception:
        return erro("Porta ou quantidade inválida.")
    antes = cfg()
    novos = {"sftp_ativo": "1" if d.get("sftp_ativo") else "0", "sftp_host": host, "sftp_porta": str(porta),
             "sftp_usuario": usuario, "sftp_pasta": pasta, "sftp_auth": d["sftp_auth"], "sftp_manter": str(manter)}
    if (host, str(porta)) != (antes["sftp_host"], antes["sftp_porta"]):
        novos["sftp_hostkey"] = ""  # servidor mudou: precisa confiar de novo
    if novos["sftp_ativo"] == "1" and not (host and usuario):
        return erro("Informe servidor e usuário para ligar.")
    cfg_salvar(novos)
    if dif := diferencas(antes, novos):
        auditar(req, "integracoes", "alterou o SFTP do backup", host, dif, sev="nota")
    return j({"ok": True})


async def sftp_testar_rota(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    c = cfg()
    if not c["sftp_host"] or not c["sftp_usuario"]:
        return erro("Salve servidor e usuário antes de testar.")
    r = await run_in_threadpool(sftp_testar, c)
    return j({"ok": True, "resultado": r})


async def sftp_confiar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    fp = str(d.get("fingerprint") or "")
    if not re.fullmatch(r"[a-z0-9\-@.]+ SHA256:[A-Za-z0-9+/]{20,}", fp):
        return erro("Impressão digital inválida.")
    cfg_salvar({"sftp_hostkey": fp})
    auditar(req, "integracoes", "confiou na chave do servidor SFTP", cfg()["sftp_host"], {"fingerprint": fp}, sev="nota")
    return j({"ok": True})


async def sftp_enviar_rota(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    if not nome_backup_ok(d.get("nome")):
        return erro("Backup não encontrado.", 404)
    ok, msg = await run_in_threadpool(sftp_enviar, d["nome"], req)
    return j({"ok": ok, "msg": msg} if ok else {"ok": False, "erro": msg}, 200 if ok else 502)


# ---------------------------------------------------------------- listas de sugestões: sites e operadoras
LISTAS = {"sites": ("site", "site", 40), "operadoras": ("operadora", "operadora", 60), "tipos": ("tipo", "tipo", 30)}  # tabela -> (coluna em circuitos, rótulo, tamanho)


def _lista(req):
    t = req.path_params.get("lista") or req.url.path.split("/")[2]
    return t, *LISTAS[t]


async def lista_itens(req):
    t, col, rot, _ = _lista(req)
    with closing(conectar()) as c:
        uso = {r[0].lower(): r[1] for r in c.execute(f"SELECT TRIM({col}), COUNT(*) FROM circuitos WHERE TRIM(COALESCE({col},''))<>'' GROUP BY LOWER(TRIM({col}))")}
        itens = [{"id": r["id"], "nome": r["nome"], "uso": uso.get(r["nome"].lower(), 0)} for r in c.execute(f"SELECT * FROM {t} ORDER BY nome COLLATE NOCASE")]
    return j({"ok": True, "itens": itens})


async def lista_criar(req):
    t, col, rot, tam = _lista(req)
    if (m := exigir_operador(req)):
        return erro(m, 403)
    nome = str((await corpo(req)).get("nome") or "").strip()
    if not nome or len(nome) > tam:
        return erro(f"Nome da {rot}: de 1 a {tam} caracteres." if rot == "operadora" else f"Nome do {rot}: de 1 a {tam} caracteres.")
    with _db_lock, closing(conectar()) as c, c:
        if c.execute(f"SELECT 1 FROM {t} WHERE nome=?", (nome,)).fetchone():
            return erro("Esse nome já está na lista.")
        c.execute(f"INSERT INTO {t}(nome) VALUES(?)", (nome,))
    auditar(req, "circuitos", f"criou {rot}", nome)
    return j({"ok": True})


async def lista_renomear(req):
    t, col, rot, tam = _lista(req)
    if (m := exigir_operador(req)):
        return erro(m, 403)
    nome = str((await corpo(req)).get("nome") or "").strip()
    if not nome or len(nome) > tam:
        return erro(f"Nome: de 1 a {tam} caracteres.")
    lid = req.path_params["id"]
    with _db_lock, closing(conectar()) as c, c:
        r = c.execute(f"SELECT nome FROM {t} WHERE id=?", (lid,)).fetchone()
        if not r:
            return erro("Item não encontrado.", 404)
        if c.execute(f"SELECT 1 FROM {t} WHERE nome=? AND id<>?", (nome, lid)).fetchone():
            return erro("Já existe um item com esse nome.")
        c.execute(f"UPDATE {t} SET nome=? WHERE id=?", (nome, lid))
        n = c.execute(f"UPDATE circuitos SET {col}=?, alterado=? WHERE LOWER(TRIM({col}))=LOWER(?)", (nome, agora(), r["nome"])).rowcount
    auditar(req, "circuitos", f"renomeou {rot}", f"{r['nome']} → {nome}", {"circuitos_atualizados": n})
    return j({"ok": True, "circuitos": n})


async def lista_apagar(req):
    t, col, rot, _ = _lista(req)
    if (m := exigir_operador(req)):
        return erro(m, 403)
    lid = req.path_params["id"]
    with _db_lock, closing(conectar()) as c, c:
        r = c.execute(f"SELECT nome FROM {t} WHERE id=?", (lid,)).fetchone()
        if not r:
            return erro("Item não encontrado.", 404)
        n = c.execute(f"SELECT COUNT(*) FROM circuitos WHERE LOWER(TRIM({col}))=LOWER(?)", (r["nome"],)).fetchone()[0]
        if n:
            return erro(f"{r['nome']} está em {n} circuito(s). Troque nesses circuitos (ou renomeie) antes de remover.")
        c.execute(f"DELETE FROM {t} WHERE id=?", (lid,))
    auditar(req, "circuitos", f"removeu {rot}", r["nome"], sev="nota")
    return j({"ok": True})


# ---------------------------------------------------------------- exportar links (Excel)
def _fmt_dt(txt):
    try:
        return datetime.strptime(txt, "%Y-%m-%d %H:%M:%S").strftime("%d/%m/%Y %H:%M")
    except (TypeError, ValueError):
        return txt or ""


def gerar_xlsx_links(grupos, circuitos, ultimas, gerado_em, usuario):
    """Planilha agrupada: aba Links (faixa por grupo + links, recolhível) e aba Resumo (fórmulas sobre Links)."""
    from openpyxl import Workbook
    from openpyxl.styles import Alignment, Border, Font, PatternFill, Side
    from openpyxl.utils import get_column_letter
    F, ROXO, CINZA = "Arial", "4C3B8F", "EEF0F4"
    cols = [("Grupo", 26), ("Site", 9), ("Modo", 15), ("Circuito", 22), ("Tipo", 10), ("Papel", 10), ("Estado", 11), ("Operadora", 14),
            ("Designação", 16), ("Velocidade", 11), ("Fabricante", 11), ("Equipamento", 22), ("Host / IP", 16), ("Porta", 7),
            ("Interface", 20), ("Última comutação", 22), ("Por", 13), ("Cadastrado em", 16)]
    borda = Border(bottom=Side(style="thin", color="D0D5DD"))
    wb = Workbook()
    ws = wb.active
    ws.title = "Links"
    ws["A1"] = "Phantom — Links cadastrados"
    ws["A1"].font = Font(name=F, size=14, bold=True, color=ROXO)
    ws["A2"] = f"Gerado em {gerado_em} por {usuario} · {len(grupos)} grupos · {len(circuitos)} circuitos"
    ws["A2"].font = Font(name=F, size=9, color="667085")
    cab = 4
    for i, (nome, larg) in enumerate(cols, 1):
        cel = ws.cell(row=cab, column=i, value=nome)
        cel.font = Font(name=F, bold=True, color="FFFFFF", size=10)
        cel.fill = PatternFill("solid", fgColor=ROXO)
        ws.column_dimensions[get_column_letter(i)].width = larg
    ws.row_dimensions[cab].height = 20
    por_grupo = {}
    for c in circuitos:
        por_grupo.setdefault(c["grupo_id"], []).append(c)
    r, n = cab + 1, len(cols)
    for g in grupos:
        lista = sorted(por_grupo.get(g["id"], []), key=lambda x: (x.get("papel") != "ativo", x["nome"]))
        modo = "Ativo / Ativo" if g.get("modo") == "ativo-ativo" else "Ativo / Standby"
        sites = sorted({(c.get("site") or "").strip() for c in lista} - {""})
        partes = [g["nome"], g.get("site") or "", ("Sites: " + ", ".join(sites)) if sites else "", modo, f"{len(lista)} circuito(s)"]
        ws.cell(row=r, column=1, value="  ·  ".join(p for p in partes if p))
        for col in range(1, n + 1):
            cel = ws.cell(row=r, column=col)
            cel.fill = PatternFill("solid", fgColor=CINZA)
            cel.font = Font(name=F, bold=True, size=10, color="1D2939")
            cel.border = Border(top=Side(style="thin", color="98A2B3"))
        ws.row_dimensions[r].height = 18
        r += 1
        for c in lista:
            ult = ultimas.get(c["id"])
            vals = [g["nome"], c.get("site") or "", modo, c["nome"], c.get("tipo") or "", "Ativo" if c.get("papel") == "ativo" else "Standby",
                    "Ligado" if c.get("ligado") else "Desligado", c.get("operadora") or "", c.get("designacao") or "",
                    c.get("velocidade") or "", FABRICANTES.get(c.get("fabricante"), {}).get("label", c.get("fabricante") or ""),
                    c.get("equipamento") or "", c.get("host") or "", c.get("porta") or 22, c.get("interface") or "",
                    f"{_fmt_dt(ult[0])} ({ult[1]})" if ult else "—", ult[2] if ult else "", _fmt_dt(c.get("criado"))]
            for col, v in enumerate(vals, 1):
                cel = ws.cell(row=r, column=col, value=v)
                cel.font = Font(name=F, size=10, color="98A2B3" if col in (1, 3) else "1D2939")
                cel.border = borda
            ws.cell(row=r, column=2).font = Font(name=F, size=10, bold=True, color="1D2939")
            ws.cell(row=r, column=7).font = Font(name=F, size=10, bold=True, color="12805C" if c.get("ligado") else "C4320A")
            ws.cell(row=r, column=14).alignment = Alignment(horizontal="center")
            ws.row_dimensions[r].outlineLevel = 1
            r += 1
    fim = max(r - 1, cab + 1)
    ws.freeze_panes = ws.cell(row=cab + 1, column=1)
    ws.auto_filter.ref = f"A{cab}:{get_column_letter(n)}{fim}"
    ws.sheet_properties.outlinePr.summaryBelow = False
    ws.sheet_view.showGridLines = False
    rs = wb.create_sheet("Resumo")
    rs.sheet_view.showGridLines = False
    rs["A1"] = "Resumo por grupo"
    rs["A1"].font = Font(name=F, size=14, bold=True, color=ROXO)
    rs["A2"] = "Contagens calculadas a partir da aba Links (atualizam se a aba for editada)."
    rs["A2"].font = Font(name=F, size=9, color="667085")
    cabs = [("Grupo", 30), ("Sites", 16), ("Modo", 15), ("Circuitos", 11), ("Ligados", 10), ("Desligados", 11), ("Ativos", 9), ("Standby", 10)]
    for i, (nome, w) in enumerate(cabs, 1):
        cel = rs.cell(row=4, column=i, value=nome)
        cel.font = Font(name=F, bold=True, color="FFFFFF", size=10)
        cel.fill = PatternFill("solid", fgColor=ROXO)
        rs.column_dimensions[get_column_letter(i)].width = w
    fx = lambda col: f"Links!${col}${cab + 1}:${col}${fim}"
    lin = 5
    for g in grupos:
        lista = por_grupo.get(g["id"], [])
        rs.cell(row=lin, column=1, value=g["nome"])
        rs.cell(row=lin, column=2, value=", ".join(sorted({(c.get("site") or "").strip() for c in lista} - {""})))
        rs.cell(row=lin, column=3, value="Ativo / Ativo" if g.get("modo") == "ativo-ativo" else "Ativo / Standby")
        rs.cell(row=lin, column=4, value=f'=COUNTIFS({fx("A")},$A{lin},{fx("D")},"<>")')
        rs.cell(row=lin, column=5, value=f'=COUNTIFS({fx("A")},$A{lin},{fx("G")},"Ligado")')
        rs.cell(row=lin, column=6, value=f'=COUNTIFS({fx("A")},$A{lin},{fx("G")},"Desligado")')
        rs.cell(row=lin, column=7, value=f'=COUNTIFS({fx("A")},$A{lin},{fx("F")},"Ativo")')
        rs.cell(row=lin, column=8, value=f'=COUNTIFS({fx("A")},$A{lin},{fx("F")},"Standby")')
        for col in range(1, 9):
            cel = rs.cell(row=lin, column=col)
            cel.font = Font(name=F, size=10, color="C4320A" if col == 6 else "1D2939")
            cel.border = borda
        lin += 1
    rs.cell(row=lin, column=1, value="Total")
    for col in range(4, 9):
        L = get_column_letter(col)
        rs.cell(row=lin, column=col, value=f"=SUM({L}5:{L}{max(lin - 1, 5)})")
    for col in range(1, 9):
        cel = rs.cell(row=lin, column=col)
        cel.font = Font(name=F, size=10, bold=True)
        cel.border = Border(top=Side(style="medium", color="1D2939"))
    rs.freeze_panes = "A5"
    wb.calculation.fullCalcOnLoad = True
    buf = io.BytesIO()
    wb.save(buf)
    return buf.getvalue()


async def links_exportar(req):
    u = req.state.usuario
    with closing(conectar()) as c:
        grupos = [dict(r) for r in c.execute("SELECT * FROM grupos ORDER BY ordem, id")]
        circs = [dict(r) for r in c.execute("SELECT * FROM circuitos")]
        ultimas = {}
        verbo = {"desligar": "desligou", "religar": "religou"}
        for r in c.execute("SELECT circuito_id, quando, acao, usuario, resultado, simulado FROM historico ORDER BY id"):
            txt = verbo.get(r["acao"], r["acao"] or "") + (", falhou" if r["resultado"] == "falhou" else "") + (", simulação" if r["simulado"] else "")
            ultimas[r["circuito_id"]] = (r["quando"], txt, r["usuario"])
    agora_dt = datetime.now(FUSO)
    dados = await run_in_threadpool(gerar_xlsx_links, grupos, circs, ultimas, agora_dt.strftime("%d/%m/%Y %H:%M"), u["usuario"])
    nome = f"phantom-links-{agora_dt.strftime('%Y-%m-%d-%H%M')}.xlsx"
    auditar(req, "circuitos", "exportou os links (Excel)", nome, {"grupos": len(grupos), "circuitos": len(circs)})
    return Response(dados, media_type="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet",
                    headers={"Content-Disposition": f'attachment; filename="{nome}"', "Cache-Control": "no-store"})


# ---------------------------------------------------------------- comandos bloqueados
# Regras (regex, sem diferenciar maiúsculas) aplicadas ao cadastrar circuito, ao adicionar ao catálogo e de novo
# na hora de executar. Editáveis em Administração › Comandos bloqueados; "padrão" = lista abaixo.
BLOQUEIOS_PADRAO = [
    {"fab": "cisco_ios", "regex": r"^\s*reload\b", "desc": "reinicia o equipamento"},
    {"fab": "cisco_ios", "regex": r"^\s*write\s+erase\b", "desc": "apaga a configuração salva"},
    {"fab": "cisco_ios", "regex": r"^\s*erase\b", "desc": "apaga arquivos / configuração"},
    {"fab": "cisco_ios", "regex": r"^\s*delete\b", "desc": "apaga arquivos da flash"},
    {"fab": "cisco_ios", "regex": r"^\s*format\b", "desc": "formata a memória"},
    {"fab": "cisco_ios", "regex": r"^\s*(no\s+)?boot\s+system\b", "desc": "troca a imagem de boot"},
    {"fab": "cisco_ios", "regex": r"^\s*config-register\b", "desc": "muda o registro de boot"},
    {"fab": "cisco_ios", "regex": r"^\s*crypto\s+key\s+zeroize\b", "desc": "apaga as chaves (derruba o SSH)"},
    {"fab": "cisco_ios", "regex": r"^\s*copy\s+(?!running-config\s+startup-config\s*$)\S+\s+(startup-config|running-config)\b", "desc": "sobrescreve a configuração"},
    {"fab": "cisco_ios", "regex": r"^\s*configure\s+replace\b", "desc": "substitui a configuração inteira"},
    {"fab": "cisco_ios", "regex": r"^\s*clear\s+(ip\s+)?bgp\s+\*", "desc": "derruba todas as sessões BGP"},
    {"fab": "cisco_ios", "regex": r"^\s*no\s+(router\s+\S+|interface\s+\S+|ip\s+routing)\b", "desc": "remove roteamento / interface"},
    {"fab": "cisco_ios", "regex": r"^\s*default\s+interface\b", "desc": "zera a configuração da interface"},
    {"fab": "cisco_ios", "regex": r"^\s*(no\s+)?username\b", "desc": "mexe em contas locais"},
    {"fab": "cisco_ios", "regex": r"^\s*(no\s+)?(aaa|enable\s+(secret|password)|line\s+vty)\b", "desc": "mexe em autenticação / acesso"},
    {"fab": "cisco_ios", "regex": r"^\s*debug\s+all\b", "desc": "pode travar o equipamento"},
    {"fab": "cisco_ios", "regex": r"^\s*sh(ow)?\s+tech(-support)?\b", "desc": "show tech-support: saída gigante, pesa na CPU do equipamento"},
    {"fab": "juniper", "regex": r"^\s*request\s+system\s+(reboot|halt|power-off|zeroize|snapshot|software)\b", "desc": "reinicia, desliga, zera ou troca o software"},
    {"fab": "juniper", "regex": r"^\s*request\s+(chassis|vmhost)\b", "desc": "reinicia hardware"},
    {"fab": "juniper", "regex": r"^\s*load\s+(override|factory-default|replace)\b", "desc": "substitui a configuração inteira"},
    {"fab": "juniper", "regex": r"^\s*rollback\s+([1-9]|[1-4][0-9])\b", "desc": "volta para uma configuração antiga"},
    {"fab": "juniper", "regex": r"^\s*delete\s*$", "desc": "apaga a configuração inteira"},
    {"fab": "juniper", "regex": r"^\s*delete\s+(system|chassis|routing-options|protocols|policy-options|security|firewall|routing-instances|snmp)\b", "desc": "apaga partes críticas da configuração"},
    {"fab": "juniper", "regex": r"^\s*delete\s+interfaces\s+\S+\s*$", "desc": "apaga a interface inteira"},
    {"fab": "juniper", "regex": r"^\s*(set|delete)\s+system\s+(root-authentication|login|services)\b", "desc": "mexe em contas e acesso"},
    {"fab": "juniper", "regex": r"^\s*file\s+(delete|copy|rename)\b", "desc": "mexe em arquivos do equipamento"},
    {"fab": "juniper", "regex": r"^\s*clear\s+bgp\s+neighbor\s*$", "desc": "derruba todas as sessões BGP"},
    {"fab": "juniper", "regex": r"^\s*request\s+support\s+information\b", "desc": "coleta de suporte: saída gigante, pesa no equipamento"},
    {"fab": "todos", "regex": r"^\s*(start\s+shell|bash|run\s+start\s+shell)\b", "desc": "abre shell do sistema"},
]
_bloq_cache = {"t": 0.0, "regras": []}


def bloqueios_regras(forcar=False):
    if forcar or time.time() - _bloq_cache["t"] > 5:
        txt = cfg()["cmd_bloqueios"]
        try:
            regras = BLOQUEIOS_PADRAO if not txt else json.loads(txt)
        except Exception:
            regras = BLOQUEIOS_PADRAO
        comp = []
        for r in regras:
            try:
                comp.append({**r, "re": re.compile(r["regex"], re.I)})
            except re.error:
                pass
        _bloq_cache.update(t=time.time(), regras=comp)
    return _bloq_cache["regras"]


def comando_bloqueado(fab, cmd):
    """Regra que bloqueia o comando (dict) ou None."""
    for r in bloqueios_regras():
        if r["fab"] in ("todos", fab) and r["re"].search(cmd or ""):
            return r
    return None


def checar_comandos(fab, cmds):
    for cmd in cmds:
        if (r := comando_bloqueado(fab, cmd)):
            u = _ctx_usuario.get()
            webhook_enfileirar("danger_zone", "Danger Zone: comando barrado", f"{u or 'Uma chamada'} tentou usar um comando bloqueado ({r['desc']}).", "aviso",
                               {"Comando": cmd[:300], "Regra": r["desc"], "Fabricante": fab, "Usuário": u or "-"})
            return f"Comando bloqueado por segurança: \"{cmd}\" ({r['desc']}). Um administrador pode rever a lista em Administração › Danger Zone."
    return None


def bloqueios_normalizar(lista):
    if not isinstance(lista, list) or len(lista) > 300:
        raise ValueError("Lista inválida.")
    out = []
    for i, r in enumerate(lista, 1):
        fab = (r or {}).get("fab", "todos")
        rx = str((r or {}).get("regex", "")).strip()
        if not rx:
            continue
        if fab not in ("todos", *FABRICANTES):
            raise ValueError(f"Linha {i}: fabricante inválido.")
        if len(rx) > 300:
            raise ValueError(f"Linha {i}: regra longa demais.")
        try:
            re.compile(rx, re.I)
        except re.error as ex:
            raise ValueError(f"Linha {i}: expressão inválida ({ex}).")
        out.append({"fab": fab, "regex": rx, "desc": str(r.get("desc", "")).strip()[:100] or "bloqueado"})
    return out


# Danger Zone: a lista só abre depois de entrar com um ADMINISTRADOR LOCAL (mesmo quem já é admin pelo ISE).
DZ_MINUTOS = 10
_dz = {}  # hash do token da sessão -> (expira, admin_local)


def dz_liberado(req):
    th = tok_hash(req.cookies.get(COOKIE, ""))
    exp, quem = _dz.get(th, (0, ""))
    if time.time() < exp:
        return quem
    _dz.pop(th, None)
    return None


def dz_negado(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    if not dz_liberado(req):
        return j({"ok": False, "dz": True, "erro": "Danger Zone: entre com um administrador local."}, 403)
    return None


async def dz_entrar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    usuario, senha = str(d.get("usuario") or "").strip(), str(d.get("senha") or "")
    chave = "dz:" + ip_cliente(req)
    if bloqueado(chave):
        return erro("Muitas tentativas erradas. Aguarde alguns minutos.", 429)
    with closing(conectar()) as c:
        u = c.execute("SELECT * FROM usuarios WHERE usuario=? AND origem='local'", (usuario,)).fetchone()
    ok = bool(u) and confere_senha(senha, u["senha_hash"]) and u["perfil"] == "admin" and u["ativo"] == 1
    if not ok:
        registra_falha(chave)
        auditar(req, "seguranca", "falhou ao entrar na Danger Zone", usuario or "?", resultado="falhou", sev="aviso")
        return erro("É preciso um usuário administrador LOCAL ativo (usuário e senha do Phantom, não do ISE).", 401)
    limpa_falha(chave)
    _dz[tok_hash(req.cookies.get(COOKIE, ""))] = (time.time() + DZ_MINUTOS * 60, u["usuario"])
    auditar(req, "seguranca", "entrou na Danger Zone", f"admin local {u['usuario']}", sev="aviso")
    return j({"ok": True, "admin_local": u["usuario"], "minutos": DZ_MINUTOS})


async def dz_sair(req):
    _dz.pop(tok_hash(req.cookies.get(COOKIE, "")), None)
    return j({"ok": True})


async def bloqueios_config(req):
    if (r := dz_negado(req)):
        return r
    txt = cfg()["cmd_bloqueios"]
    regras = BLOQUEIOS_PADRAO if not txt else json.loads(txt)
    return j({"ok": True, "padrao": not txt, "regras": regras, "admin_local": dz_liberado(req),
              "dz_ate": datetime.fromtimestamp(_dz[tok_hash(req.cookies.get(COOKIE, ""))][0], FUSO).strftime("%H:%M"),
              "fabricantes": {"todos": "Todos", **{k: v["label"] for k, v in FABRICANTES.items()}}})


async def bloqueios_salvar(req):
    if (r := dz_negado(req)):
        return r
    d = await corpo(req)
    admin_local = dz_liberado(req)
    antes = [r["regex"] for r in bloqueios_regras(forcar=True)]
    if d.get("restaurar_padrao"):
        cfg_salvar({"cmd_bloqueios": ""})
        depois = [r["regex"] for r in BLOQUEIOS_PADRAO]
    else:
        try:
            regras = bloqueios_normalizar(d.get("regras"))
        except ValueError as ex:
            return erro(str(ex))
        cfg_salvar({"cmd_bloqueios": json.dumps(regras, ensure_ascii=False)})
        depois = [r["regex"] for r in regras]
    bloqueios_regras(forcar=True)
    auditar(req, "seguranca", "alterou os comandos bloqueados", "padrão" if d.get("restaurar_padrao") else f"{len(depois)} regras",
            {"admin_local": admin_local, "removidas": [x for x in antes if x not in depois], "incluidas": [x for x in depois if x not in antes]}, sev="aviso")
    return j({"ok": True})


async def bloqueios_testar(req):
    if (r := dz_negado(req)):
        return r
    d = await corpo(req)
    fab = d.get("fab") if d.get("fab") in FABRICANTES else "cisco_ios"
    r = comando_bloqueado(fab, str(d.get("cmd") or ""))
    return j({"ok": True, "bloqueado": bool(r), "regra": {k: r[k] for k in ("fab", "regex", "desc")} if r else None})


# ---------------------------------------------------------------- sessões (inatividade, lista, encerrar)
def sessao_inatividade_min():
    return politica("sessao_inatividade")


def _agente_curto(ua):
    ua = ua or ""
    so = next((n for k, n in (("iPhone", "iPhone"), ("iPad", "iPad"), ("Android", "Android"), ("Windows", "Windows"),
                              ("Mac OS", "Mac"), ("Linux", "Linux")) if k in ua), "")
    nav = next((n for k, n in (("Edg/", "Edge"), ("OPR/", "Opera"), ("Chrome/", "Chrome"), ("CriOS", "Chrome"),
                               ("Firefox/", "Firefox"), ("FxiOS", "Firefox"), ("Safari/", "Safari")) if k in ua), "")
    return " · ".join(x for x in (nav, so) if x) or (ua[:40] or "?")


async def sessoes_lista(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    meu = tok_hash(req.cookies.get(COOKIE, ""))
    with closing(conectar()) as c:
        rows = [dict(r) for r in c.execute("SELECT * FROM sessoes WHERE expira>? ORDER BY COALESCE(ultimo, criada) DESC", (time.time(),))]
    fmt = lambda t: datetime.fromtimestamp(t, FUSO).strftime("%d/%m %H:%M") if t else ""
    itens = [{"id": r["token_hash"][:16], "usuario": r["usuario"], "perfil": r["perfil"], "origem": r["origem"],
              "ip": r.get("ip") or "", "aparelho": _agente_curto(r.get("agente")), "inicio": fmt(r["criada"]),
              "ultimo": fmt(r.get("ultimo") or r["criada"]), "expira": fmt(r["expira"]), "minha": r["token_hash"] == meu} for r in rows]
    return j({"ok": True, "itens": itens, "politicas": {k: politica(k) for k in POLITICAS},
              "limites": {k: [v[1], v[2]] for k, v in POLITICAS.items()}, "seu_ip": ip_cliente(req)})


async def sessao_encerrar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    sid = req.path_params["sid"]
    if not re.fullmatch(r"[0-9a-f]{16}", sid):
        return erro("Sessão inválida.")
    with _db_lock, closing(conectar()) as c, c:
        r = c.execute("SELECT usuario, ip FROM sessoes WHERE substr(token_hash,1,16)=?", (sid,)).fetchone()
        n = c.execute("DELETE FROM sessoes WHERE substr(token_hash,1,16)=?", (sid,)).rowcount
    if not n:
        return erro("Sessão não encontrada (já terminou?).", 404)
    auditar(req, "acesso", "encerrou sessão de outro aparelho", r["usuario"], {"ip": r["ip"]}, sev="nota")
    return j({"ok": True})


async def sessoes_encerrar_outras(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    if (m := await checar_senha(req, d.get("senha", ""))):
        return erro(m, 401)
    with _db_lock, closing(conectar()) as c, c:
        n = c.execute("DELETE FROM sessoes WHERE token_hash<>?", (tok_hash(req.cookies.get(COOKIE, "")),)).rowcount
    auditar(req, "acesso", "encerrou todas as outras sessões", f"{n} sessões", sev="aviso")
    return j({"ok": True, "encerradas": n})


async def sessoes_config_salvar(req):
    """Salva as políticas de acesso (inatividade, duração da sessão, bloqueio de login, senha mínima)."""
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    novos, dif = {}, {}
    for k, (pad, mn, mx, rot) in POLITICAS.items():
        if k not in d:
            continue
        try:
            v = int(d[k])
        except (TypeError, ValueError):
            return erro(f"Valor inválido: {rot}.")
        if not ((k == "sessao_inatividade" and v == 0) or mn <= v <= mx):
            faixa = f"0 (desligado) ou {5}–{mx}" if k == "sessao_inatividade" else f"{mn}–{mx}"
            return erro(f"{rot.capitalize()}: use {faixa}.")
        if k == "sessao_inatividade" and 0 < v < 5:
            return erro("Inatividade: use 0 (desligado) ou de 5 a 1440 minutos.")
        if v != politica(k):
            dif[rot] = [politica(k), v]
        novos[k] = str(v)
    if novos:
        cfg_salvar(novos)
        _pol_cache["t"] = 0
    if dif:
        auditar(req, "seguranca", "alterou as políticas de acesso", ", ".join(dif), dif, sev="nota")
    return j({"ok": True, "politicas": {k: politica(k) for k in POLITICAS}})


# ---------------------------------------------------------------- cabeçalhos de segurança
CABECALHOS_SEG = {
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
    "Content-Security-Policy": "frame-ancestors 'none'; base-uri 'self'; form-action 'self'; object-src 'none'",
    "Referrer-Policy": "no-referrer",
    "Permissions-Policy": "camera=(), microphone=(), geolocation=(), payment=(), usb=()",
    "Cross-Origin-Opener-Policy": "same-origin",
}


def com_cabecalhos(resp):
    for k, v in CABECALHOS_SEG.items():
        resp.headers.setdefault(k, v)
    return resp


# ---------------------------------------------------------------- controle de acesso por IP (whitelist)
# Administração › Controle de acesso. Ligado, só IPs/blocos da lista abrem o Phantom (inclusive a tela de login).
# 127.0.0.1/::1 sempre passam (o próprio computador). Emergência: PHANTOM_WHITELIST=0 no .env desliga a checagem.
import ipaddress  # noqa: E402

ACL_FORCADO_OFF = os.environ.get("PHANTOM_WHITELIST", "auto").strip().lower() in ("0", "off", "nao", "não", "false", "desligado")
# Lista fixa no .env / env.txt (ex.: PHANTOM_WHITELIST_IPS=10.33.0.0/16, 192.168.68.76). Definida, liga o controle
# e soma com a lista da tela; só se muda editando o arquivo e reiniciando.
ACL_ENV_REDES, ACL_ENV_INVALIDOS = [], []
for _item in re.split(r"[,;\s]+", os.environ.get("PHANTOM_WHITELIST_IPS", "")):
    if not _item:
        continue
    try:
        _rede = ipaddress.ip_network(_item, strict=False)
        if _rede.prefixlen == 0:
            raise ValueError
        ACL_ENV_REDES.append(_rede)
    except ValueError:
        ACL_ENV_INVALIDOS.append(_item)
if ACL_ENV_INVALIDOS:
    print("PHANTOM_WHITELIST_IPS: ignorados (inválidos ou 0.0.0.0/0):", ", ".join(ACL_ENV_INVALIDOS), flush=True)
ACL_MAX = 200
_acl_cache = {"t": 0.0, "ativo": False, "redes": []}
_acl_negados = {}  # ip -> último registro no log (não inunda o log)
DOCKER_INTERNAS = [ipaddress.ip_network(n) for n in ("172.16.0.0/12", "192.168.65.0/24", "10.0.2.0/24")]


def _ip_obj(ip):
    try:
        a = ipaddress.ip_address((ip or "").split("%", 1)[0])
    except ValueError:
        return None
    return a.ipv4_mapped or a if isinstance(a, ipaddress.IPv6Address) else a


def acl_normalizar(lista):
    """Valida e normaliza [{rede, desc}]. Levanta ValueError com mensagem pronta."""
    saida, vistas = [], set()
    if not isinstance(lista, list):
        raise ValueError("Lista inválida.")
    if len(lista) > ACL_MAX:
        raise ValueError(f"Máximo de {ACL_MAX} entradas.")
    for i, it in enumerate(lista, 1):
        txt = str((it or {}).get("rede", "")).strip()
        desc = str((it or {}).get("desc", "")).strip()[:80]
        if not txt:
            continue
        try:
            rede = ipaddress.ip_network(txt, strict=False)
        except ValueError:
            raise ValueError(f"Linha {i}: \"{txt}\" não é um IP ou bloco válido (ex.: 10.20.0.0/16, 192.168.68.76).")
        if rede.prefixlen == 0:
            raise ValueError(f"Linha {i}: {rede} libera qualquer endereço — desligue o controle em vez disso.")
        if str(rede) in vistas:
            continue
        vistas.add(str(rede))
        saida.append({"rede": str(rede), "desc": desc})
    return saida


def acl_estado(forcar=False):
    if forcar or time.time() - _acl_cache["t"] > 5:
        c = cfg()
        try:
            redes = [ipaddress.ip_network(x["rede"], strict=False) for x in json.loads(c["acl_redes"] or "[]")]
        except Exception:
            redes = []
        _acl_cache.update(t=time.time(), ativo=c["acl_ativo"] == "1" or bool(ACL_ENV_REDES), redes=redes + ACL_ENV_REDES)
    return _acl_cache


def acl_permite(ip, redes=None, ativo=None):
    est = acl_estado()
    ativo = est["ativo"] if ativo is None else ativo
    if ACL_FORCADO_OFF or not ativo:
        return True
    a = _ip_obj(ip)
    if a is None:
        return False
    if a.is_loopback:
        return True
    return any(a in r for r in (est["redes"] if redes is None else list(redes) + ACL_ENV_REDES) if a.version == r.version)


def acl_registrar_negado(req, ip):
    agora_s = time.time()
    if agora_s - _acl_negados.get(ip, 0) < 600:
        return
    _acl_negados[ip] = agora_s
    if len(_acl_negados) > 5000:
        _acl_negados.clear()
    auditar(req, "acesso", "acesso bloqueado pelo controle de acesso (IP fora da lista)", ip,
            {"caminho": req.url.path[:120]}, resultado="falhou", usuario="?", sev="aviso")


PAGINA_NEGADA = """<!doctype html><html lang="pt-BR"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Phantom — acesso não permitido</title><style>body{margin:0;min-height:100vh;display:grid;place-items:center;background:#0d1117;color:#e6edf3;
font:15px system-ui,sans-serif}div{max-width:420px;padding:28px;border:1px solid #30363d;border-radius:12px;background:#161b22;text-align:center}
b{font-family:ui-monospace,Consolas,monospace}</style></head><body><div><h2 style="margin-top:0">Acesso não permitido</h2>
<p>O endereço <b>{ip}</b> não está na lista de acesso do Phantom.</p><p style="color:#8b949e">Peça ao administrador para liberar o seu IP ou bloco.</p></div></body></html>"""


def acl_cfg_pub(req):
    c = cfg()
    ip = ip_cliente(req)
    a = _ip_obj(ip)
    return {"ativo": c["acl_ativo"] == "1", "redes": json.loads(c["acl_redes"] or "[]"), "forcado_off": ACL_FORCADO_OFF,
            "env_redes": [str(r) for r in ACL_ENV_REDES], "env_invalidos": ACL_ENV_INVALIDOS,
            "seu_ip": ip, "seu_ip_liberado": acl_permite(ip, ativo=True),
            "ip_interno_docker": bool(a and a.version == 4 and any(a in n for n in DOCKER_INTERNAS) and not a.is_loopback)}


async def acl_config(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    return j({"ok": True, **acl_cfg_pub(req)})


async def acl_salvar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    if (m := await checar_senha(req, d.get("senha", ""))):
        return erro(m, 401)
    try:
        redes = acl_normalizar(d.get("redes") or [])
    except ValueError as ex:
        return erro(str(ex))
    ativo = bool(d.get("ativo"))
    if ativo and not redes and not ACL_ENV_REDES:
        return erro("Cadastre pelo menos um IP ou bloco antes de ligar o controle.")
    ip = ip_cliente(req)
    if ativo and not acl_permite(ip, [ipaddress.ip_network(r["rede"]) for r in redes], ativo=True):
        return erro(f"O seu IP atual ({ip}) não está na lista: salvar assim tiraria o seu acesso. Inclua o seu IP ou bloco.")
    antes = acl_cfg_pub(req)
    cfg_salvar({"acl_ativo": "1" if ativo else "0", "acl_redes": json.dumps(redes, ensure_ascii=False)})
    acl_estado(forcar=True)
    auditar(req, "acesso", "alterou o controle de acesso por IP", "ligado" if ativo else "desligado",
            diferencas({"ativo": antes["ativo"], "redes": [r["rede"] for r in antes["redes"]]},
                       {"ativo": ativo, "redes": [r["rede"] for r in redes]}), sev="aviso")
    return j({"ok": True, **acl_cfg_pub(req)})


# ---------------------------------------------------------------- certificado (HTTPS)
# Importado em Administração › Certificado (PEM ou PFX). Fica em DATA/tls (cert.pem = certificado + cadeia,
# key.pem = chave sem senha, permissão 600). Vale a partir do próximo início: ao aplicar, o Phantom sai com
# código 3 e o Docker (restart: unless-stopped) ou o "Iniciar Phantom.bat" sobem de novo já em HTTPS.
# Saída de emergência: PHANTOM_HTTPS=0 no .env força HTTP mesmo com certificado guardado.
TLS_DIR = DATA / "tls"
TLS_CERT = TLS_DIR / "cert.pem"
TLS_KEY = TLS_DIR / "key.pem"
HTTPS_FORCADO_OFF = os.environ.get("PHANTOM_HTTPS", "auto").strip().lower() in ("0", "off", "nao", "não", "false", "desligado", "http")
TLS_AVISO_DIAS = 30
_tls_erro_inicio = ""


def _tls_carregavel(cert_path, key_path):
    ctx = ssl.create_default_context(ssl.Purpose.CLIENT_AUTH)
    ctx.load_cert_chain(str(cert_path), str(key_path))


def _tls_decidir():
    global _tls_erro_inicio
    if HTTPS_FORCADO_OFF or not (TLS_CERT.exists() and TLS_KEY.exists()):
        return False
    try:
        _tls_carregavel(TLS_CERT, TLS_KEY)
        return True
    except Exception as ex:  # certificado guardado não abre: sobe em HTTP para não trancar ninguém fora
        _tls_erro_inicio = f"{type(ex).__name__}: {ex}"
        print("certificado guardado não pôde ser usado, subindo em HTTP:", _tls_erro_inicio, flush=True)
        return False


TLS_ATIVO = _tls_decidir()


def _tls_dt(d):
    return d.astimezone(FUSO).strftime("%d/%m/%Y %H:%M")


def tls_info(cert, cadeia=()):
    from cryptography import x509
    from cryptography.hazmat.primitives import hashes
    from cryptography.x509.oid import NameOID
    try:
        san = cert.extensions.get_extension_for_class(x509.SubjectAlternativeName).value
        dns, ips = san.get_values_for_type(x509.DNSName), [str(i) for i in san.get_values_for_type(x509.IPAddress)]
    except x509.ExtensionNotFound:
        dns, ips = [], []
    cn = [a.value for a in cert.subject.get_attributes_for_oid(NameOID.COMMON_NAME)]
    emissor_cn = [a.value for a in cert.issuer.get_attributes_for_oid(NameOID.COMMON_NAME)]
    fim = cert.not_valid_after_utc
    agora_utc = datetime.now(fim.tzinfo)
    fp = cert.fingerprint(hashes.SHA256()).hex().upper()
    return {
        "nome": cn[0] if cn else cert.subject.rfc4514_string(),
        "emissor": emissor_cn[0] if emissor_cn else cert.issuer.rfc4514_string(),
        "autoassinado": cert.issuer == cert.subject,
        "dns": dns, "ips": ips,
        "inicio": _tls_dt(cert.not_valid_before_utc), "fim": _tls_dt(fim),
        "dias": (fim - agora_utc).days, "vencido": fim <= agora_utc,
        "fingerprint": ":".join(fp[i:i + 2] for i in range(0, len(fp), 2)),
        "cadeia": [(c.subject.get_attributes_for_oid(NameOID.COMMON_NAME) or [None])[0].value
                   if c.subject.get_attributes_for_oid(NameOID.COMMON_NAME) else c.subject.rfc4514_string() for c in cadeia],
    }


def tls_cobre(info, host):
    """O certificado vale para o endereço usado no navegador? (IP no SAN de IP; nome no SAN de DNS, com curinga)."""
    import ipaddress
    host = (host or "").strip().lower()
    if host.startswith("["):
        host = host[1:].split("]", 1)[0]
    elif host.count(":") == 1:
        host = host.split(":", 1)[0]
    if not host:
        return None
    try:
        ipaddress.ip_address(host)
        return host in info["ips"]
    except ValueError:
        pass
    for n in info["dns"]:
        n = n.lower()
        if n == host or (n.startswith("*.") and host.count(".") == n.count(".") and host.endswith(n[1:])):
            return True
    return False


def tls_ler_pedido(d):
    """Lê o certificado enviado pela tela. Retorna (cert, cadeia, chave) ou levanta ValueError com mensagem pronta."""
    from cryptography import x509
    from cryptography.hazmat.primitives import serialization
    from cryptography.hazmat.primitives.asymmetric import ec, rsa
    from cryptography.hazmat.primitives.serialization import pkcs12
    if (d.get("formato") or "pem") == "pfx":
        try:
            raw = base64.b64decode(d.get("pfx") or "", validate=True)
        except Exception:
            raise ValueError("Arquivo PFX inválido.")
        if not raw:
            raise ValueError("Escolha o arquivo .pfx / .p12.")
        if len(raw) > 300_000:
            raise ValueError("Arquivo PFX grande demais.")
        senha = (d.get("pfx_senha") or "").encode()
        try:
            chave, cert, extras = pkcs12.load_key_and_certificates(raw, senha or None)
        except Exception:
            raise ValueError("Não consegui abrir o PFX: senha errada ou arquivo inválido.")
        if chave is None or cert is None:
            raise ValueError("O PFX precisa ter o certificado E a chave privada.")
        certs = [cert] + list(extras or [])
    else:
        txt_cert, txt_cadeia, txt_chave = (d.get("cert") or ""), (d.get("cadeia") or ""), (d.get("chave") or "")
        if sum(map(len, (txt_cert, txt_cadeia, txt_chave))) > 300_000:
            raise ValueError("Arquivos grandes demais.")
        if "BEGIN CERTIFICATE" not in txt_cert:
            raise ValueError("Escolha o arquivo do certificado (PEM: começa com -----BEGIN CERTIFICATE-----).")
        if "PRIVATE KEY" not in txt_chave:
            raise ValueError("Escolha o arquivo da chave privada (PEM: -----BEGIN … PRIVATE KEY-----).")
        try:
            certs = x509.load_pem_x509_certificates((txt_cert + "\n" + txt_cadeia).encode())
        except Exception:
            raise ValueError("Certificado PEM inválido.")
        senha = (d.get("chave_senha") or "").encode()
        try:
            chave = serialization.load_pem_private_key(txt_chave.encode(), password=senha or None)
        except TypeError:
            raise ValueError("A chave privada está protegida por senha: informe a senha da chave." if not senha
                             else "Essa chave não tem senha: deixe o campo da senha da chave vazio.")
        except Exception:
            raise ValueError("Não consegui abrir a chave privada (arquivo inválido ou senha errada).")
    if not isinstance(chave, (rsa.RSAPrivateKey, ec.EllipticCurvePrivateKey)):
        raise ValueError("Tipo de chave não aceito: use RSA ou ECDSA.")
    pub = lambda k: k.public_bytes(serialization.Encoding.DER, serialization.PublicFormat.SubjectPublicKeyInfo)
    alvo = pub(chave.public_key())
    folha = next((c for c in certs if pub(c.public_key()) == alvo), None)
    if folha is None:
        raise ValueError("A chave privada não corresponde a nenhum certificado enviado.")
    cadeia = [c for c in certs if c is not folha]
    agora_utc = datetime.now(folha.not_valid_after_utc.tzinfo)
    if folha.not_valid_after_utc <= agora_utc:
        raise ValueError(f"Certificado vencido em {_tls_dt(folha.not_valid_after_utc)}.")
    if folha.not_valid_before_utc > agora_utc:
        raise ValueError(f"Certificado só passa a valer em {_tls_dt(folha.not_valid_before_utc)} (confira o relógio).")
    return folha, cadeia, chave


def tls_atual():
    """(info, erro) do certificado guardado."""
    if not TLS_CERT.exists():
        return None, ""
    try:
        from cryptography import x509
        certs = x509.load_pem_x509_certificates(TLS_CERT.read_bytes())
        return tls_info(certs[0], certs[1:]), ""
    except Exception as ex:
        return None, f"{type(ex).__name__}: {ex}"


def _gravar_privado(caminho: Path, dados: bytes):
    tmp = caminho.with_name(caminho.name + ".novo")
    fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(dados)
    return tmp


def tls_gravar(cert, cadeia, chave):
    from cryptography.hazmat.primitives import serialization
    TLS_DIR.mkdir(parents=True, exist_ok=True)
    pem = b"".join(c.public_bytes(serialization.Encoding.PEM) for c in [cert, *cadeia])
    key = chave.private_bytes(serialization.Encoding.PEM, serialization.PrivateFormat.PKCS8, serialization.NoEncryption())
    tc, tk = _gravar_privado(TLS_CERT, pem), _gravar_privado(TLS_KEY, key)
    try:
        _tls_carregavel(tc, tk)  # garante que o servidor vai conseguir abrir antes de trocar
    except Exception:
        tc.unlink(missing_ok=True); tk.unlink(missing_ok=True)
        raise
    os.replace(tk, TLS_KEY)
    os.replace(tc, TLS_CERT)


def reiniciar_servidor(seg=1.5):
    def _sai():
        time.sleep(seg)
        print("reiniciando para aplicar a mudança de certificado/HTTPS", flush=True)
        os._exit(3)
    threading.Thread(target=_sai, daemon=True, name="reinicio").start()


_tls_aviso_dia = ""


def tls_verificar_vencimento():
    """Uma vez por dia: avisa no log do sistema (e syslog) se o certificado vence em até 30 dias."""
    global _tls_aviso_dia
    hoje = datetime.now(FUSO).strftime("%Y-%m-%d")
    if _tls_aviso_dia == hoje or not TLS_ATIVO:
        return
    info, _ = tls_atual()
    _tls_aviso_dia = hoje
    if info and info["dias"] <= TLS_AVISO_DIAS:
        auditar(None, "certificado", "certificado HTTPS perto de vencer" if not info["vencido"] else "certificado HTTPS vencido",
                info["nome"], {"vence": info["fim"], "dias": info["dias"]}, resultado="ok" if not info["vencido"] else "falhou",
                usuario="sistema", sev="aviso" if not info["vencido"] else "erro")


def tls_resumo_sessao():
    if not TLS_ATIVO:
        return {"ativo": False}
    info, _ = tls_atual()
    return {"ativo": True, "dias": info["dias"] if info else None, "fim": info["fim"] if info else ""}


async def tls_status(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    info, falha = tls_atual()
    return j({"ok": True, "ativo": TLS_ATIVO, "guardado": TLS_CERT.exists() and TLS_KEY.exists(),
              "forcado_http": HTTPS_FORCADO_OFF, "erro_inicio": _tls_erro_inicio, "erro_leitura": falha,
              "info": info, "cobre": tls_cobre(info, req.headers.get("host")) if info else None,
              "esquema": req.url.scheme, "porta": PORTA, "host": req.headers.get("host", "")})


async def tls_previa(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    try:
        cert, cadeia, _ = await run_in_threadpool(tls_ler_pedido, d)
    except ValueError as ex:
        return erro(str(ex))
    info = tls_info(cert, cadeia)
    return j({"ok": True, "info": info, "cobre": tls_cobre(info, req.headers.get("host"))})


async def tls_aplicar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    if (m := await checar_senha(req, d.get("senha", ""))):
        return erro(m, 401)
    try:
        cert, cadeia, chave = await run_in_threadpool(tls_ler_pedido, d)
    except ValueError as ex:
        return erro(str(ex))
    info = tls_info(cert, cadeia)
    try:
        await run_in_threadpool(tls_gravar, cert, cadeia, chave)
    except Exception as ex:
        auditar(req, "certificado", "falhou ao importar certificado HTTPS", info["nome"], {"erro": type(ex).__name__}, resultado="falhou", sev="erro")
        return erro(f"O servidor não conseguiu usar esse certificado ({type(ex).__name__}). Nada foi alterado.", 500)
    auditar(req, "certificado", "importou certificado HTTPS", info["nome"],
            {"emissor": info["emissor"], "vence": info["fim"], "dns": info["dns"], "ips": info["ips"], "fingerprint": info["fingerprint"]}, sev="aviso")
    if HTTPS_FORCADO_OFF:
        return j({"ok": True, "reiniciando": False, "info": info,
                  "aviso": "Certificado guardado, mas o .env tem PHANTOM_HTTPS=0: o Phantom continua em HTTP até você tirar essa linha e reiniciar."})
    reiniciar_servidor()
    return j({"ok": True, "reiniciando": True, "info": info})


async def tls_remover(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    if (m := await checar_senha(req, d.get("senha", ""))):
        return erro(m, 401)
    info, _ = tls_atual()
    for p in (TLS_CERT, TLS_KEY):
        p.unlink(missing_ok=True)
    auditar(req, "certificado", "removeu certificado HTTPS (volta para HTTP)", info["nome"] if info else "", sev="aviso")
    reiniciar = TLS_ATIVO
    if reiniciar:
        reiniciar_servidor()
    return j({"ok": True, "reiniciando": reiniciar})


# ---------------------------------------------------------------- Central de APIs (rotas customizáveis, só "show")
# Menu APIs: cada API é uma rota POST /api/x/<rota> que abre UMA sessão SSH no equipamento informado na chamada
# ("host") e roda a lista de comandos cadastrada, com variáveis {nome} preenchidas pelo corpo JSON.
# Só comandos de consulta (show) — configuração é recusada no cadastro e de novo na execução.
# Autenticação de sistemas: token (Authorization: Bearer phk_... ou X-API-Key). A whitelist de IP vale aqui também.
# Conta SSH de serviço no .env: API_SSH_USUARIO / API_SSH_SENHA (opcional API_SSH_ENABLE); sem elas usa SSH_USUARIO/SSH_SENHA.
import asyncio  # noqa: E402

API_FAB = {  # chave -> (rótulo, device_type do netmiko, fabricante base p/ comandos bloqueados)
    "cisco_ios": ("Cisco IOS / IOS-XE", "cisco_ios", "cisco_ios"),
    "cisco_nxos": ("Cisco NX-OS", "cisco_nxos", "cisco_ios"),
    "juniper": ("Juniper (Junos)", "juniper_junos", "juniper"),
    "aruba": ("Aruba Wi-Fi (Mobility Conductor / MD)", "aruba_os", "aruba"),
    "aci": ("Cisco ACI (APIC REST)", None, "aci"),
    "infinera_g30": ("Infinera", "generic", "infinera"),
    "f5": ("F5 BIG-IP (tmsh)", "generic", "f5"),
}
# F5: SSH; se a conta cai no bash ([user@host:...] ~ #), cada comando roda como tmsh -q -c '...' | cat (sem pager);
# se cai direto no tmsh ((tmos)#), roda no tmsh com o pager desligado. Aceita "show" e "list" (list só exibe a configuração).
# Conta: F5_API_USUARIO/F5_API_SENHA do .env (a mesma conta de leitura do módulo F5); sem elas, a conta da API.
# DWDM (Infinera Groove G30): netmiko sem tipo próprio para o G30, então usa "generic" e lê cada saída por tempo
# (send_command_timing), tratando paginação "--More--". Conta: DWDM_USUARIO/DWDM_SENHA no .env (sem elas, a conta da API).
DWDM_MAIS = re.compile(r"(--\s*More\s*--|<---\s*More\s*--->|Press any key|\(more\)|-- ?more ?--)\s*$", re.I)
# ACI: cada "comando" é uma consulta GET na API REST do APIC (ex.: /api/node/class/bgpPeerEntry.json). O Phantom faz o
# login (aaaLogin) com ACI_USUARIO/ACI_SENHA do .env e guarda o cookie; quem chama só manda o token do Phantom.
ACI_PATH_RE = re.compile(r"^/api/(node/)?(class|mo)/[A-Za-z0-9_.\-/\[\]:]{1,200}\.json(\?[A-Za-z0-9_.,:=&()\"'\-/\[\]%| ]{0,400})?$")
# Aruba: variáveis que o Phantom preenche sozinho quando a API roda "no MD do cliente" (não vêm na chamada)
ARUBA_AUTO = {"ap": "nome do AP do cliente", "md": "nome do MD (controller)", "controller": "IP da controller",
              "ip_cliente": "IP do cliente", "usuario_wifi": "usuário da sessão", "ssid": "SSID", "role": "role"}
# comandos de contexto aceitos só nas APIs Aruba (entrar no MD a partir do Conductor); o resto continua só "show"
ARUBA_CTX_RE = re.compile(r"(?i)^(cd\s+[A-Za-z0-9_.:/\-]{1,80}|mdc?|no\s+paging)$")
API_TIPOS_VAR = {  # tipo -> (rótulo, regex do valor, exemplo)
    "ip": ("Endereço IP", None, "10.29.0.3"),
    "prefixo": ("Rede / prefixo", None, "10.80.240.0/24"),
    "interface": ("Interface", r"[A-Za-z][A-Za-z0-9/.:\-]{0,47}", "Eth5/12"),
    "numero": ("Número", r"\d{1,10}", "1688"),
    "nome": ("Nome (VRF, policy…)", r"[A-Za-z0-9_.:/\-]{1,64}", "EXTRANET"),
    "texto": ("Texto livre", r"[A-Za-z0-9 _.:/@#,=+\-]{1,80}", "detail"),
    "mac": ("Endereço MAC", None, "f0:20:ff:b4:9c:fe"),
    "usuario": ("Usuário (login)", r"[A-Za-z0-9_.@\-]{1,64}", "u002788"),
}
API_RESERVADAS = {"host", "porta"}
API_PIPES_OK = {"include", "inc", "i", "exclude", "exc", "e", "begin", "beg", "b", "section", "sec", "s", "count", "c",
                "no-more", "json", "json-pretty", "xml", "last", "head", "tail", "grep", "egrep", "wc", "sort", "uniq",
                "match", "except", "display", "find", "trim", "resolve", "format"}
API_PROIBIDO = re.compile(r"[\r\n;`$<>\\]")
API_VAR_RE = re.compile(r"\{([A-Za-z_][A-Za-z0-9_]{0,30})\}")
API_SLUG_RE = re.compile(r"[a-z0-9][a-z0-9\-]{1,48}")
API_HOST_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9.\-]{0,252}")
API_MAX_CMDS = 60
API_PARALELO = max(1, int(os.environ.get("PHANTOM_API_PARALELO", "4") or 4))
_api_sem = None


def api_cmd_problema(cmd, fab=None):
    """Mensagem se o comando não for uma consulta segura; None se ok."""
    cmd = (cmd or "").strip()
    if fab == "aruba" and ARUBA_CTX_RE.fullmatch(cmd):
        return None
    if fab == "aci":
        if not cmd:
            return "consulta vazia"
        if API_PROIBIDO.search(cmd):
            return "caractere não permitido (quebra de linha, ; ` $ < > \\)"
        if re.search(r"(?i)aaa(Login|Logout|Refresh)", cmd):
            return "login/logout do APIC é feito pelo Phantom, não entra como consulta"
        if not ACI_PATH_RE.fullmatch(cmd):
            return "use uma consulta GET do APIC, ex.: /api/node/class/bgpPeerEntry.json ou /api/mo/uni/tn-X.json?query-target=children"
        return None
    if not cmd:
        return "comando vazio"
    if len(cmd) > 300:
        return "comando muito longo (máx. 300 caracteres)"
    if API_PROIBIDO.search(cmd):
        return "caractere não permitido (quebra de linha, ; ` $ < > \\)"
    partes = cmd.split("|")
    if fab == "f5":
        if "'" in cmd or '"' in cmd:
            return "aspas não são permitidas nos comandos do F5"
        if not re.match(r"(?i)^(show|list)\s+\S", partes[0].strip()):
            return "só comandos de consulta do tmsh: precisa começar com \"show\" ou \"list\""
    elif not re.match(r"(?i)^(show|sh)\s+\S", partes[0].strip()):
        return "só comandos de consulta: precisa começar com \"show\""
    for p in partes[1:]:
        mod = (p.strip().split() or [""])[0].lower()
        if mod not in API_PIPES_OK:
            return f"filtro \"| {mod}\" não permitido (use include, exclude, begin, section, count, no-more, match…)"
    return None


def api_valor_ok(tipo, v):
    v = str(v if v is not None else "").strip()
    if not v:
        return None
    if tipo == "ip":
        try:
            ipaddress.ip_address(v); return v
        except ValueError:
            return None
    if tipo == "prefixo":
        try:
            ipaddress.ip_network(v, strict=False); return v
        except ValueError:
            return None
    if tipo == "mac":  # aceita aa:bb:.., AA-BB-.., aabb.ccdd.eeff, aabbccddeeff → devolve aa:bb:cc:dd:ee:ff
        h = re.sub(r"[:\-.]", "", v).lower()
        if not re.fullmatch(r"[0-9a-f]{12}", h) or not re.fullmatch(r"[0-9A-Fa-f:\-.]{12,17}", v):
            return None
        return ":".join(h[i:i + 2] for i in range(0, 12, 2))
    rx = API_TIPOS_VAR.get(tipo, API_TIPOS_VAR["texto"])[1]
    return v if re.fullmatch(rx, v) else None


def api_rota_dict(r):
    d = dict(r)
    d["comandos"] = json.loads(d["comandos"] or "[]")
    d["variaveis"] = json.loads(d["variaveis"] or "{}")
    d["ativo"] = bool(d["ativo"])
    d["hosts"] = json.loads(d.get("hosts") or "[]")
    d["host_livre"] = bool(d.get("host_livre", 1))
    try:
        d["opcoes"] = json.loads(d.get("opcoes") or "{}")
    except ValueError:
        d["opcoes"] = {}
    d["fabricante_label"] = API_FAB.get(d["fabricante"], (d["fabricante"],))[0]
    d["caminho"] = f"/api/x/{d['slug']}"
    return d


def api_validar_rota(d, id_atual=None):
    """(erro, campos) — normaliza e valida o cadastro de uma API."""
    nome = str(d.get("nome") or "").strip()[:80]
    slug = str(d.get("slug") or "").strip().lower()
    fab = d.get("fabricante") or "cisco_ios"
    if not nome:
        return "Dê um nome para a API.", None
    if not API_SLUG_RE.fullmatch(slug):
        return "Rota inválida: use letras minúsculas, números e hífen (ex.: show-interface), de 2 a 49 caracteres.", None
    if slug in ("logs", "docs", "openapi-json", "syslog"):
        return f"O nome {slug} é reservado pelo Phantom. Escolha outro.", None
    if fab not in API_FAB:
        return "Tipo de equipamento inválido.", None
    cmds = d.get("comandos") or []
    if isinstance(cmds, str):
        cmds = cmds.splitlines()
    cmds = [str(x).strip() for x in cmds if str(x).strip()]
    if not cmds:
        return "Cadastre pelo menos um comando.", None
    if len(cmds) > API_MAX_CMDS:
        return f"No máximo {API_MAX_CMDS} comandos por API.", None
    opc_in = d.get("opcoes") if isinstance(d.get("opcoes"), dict) else {}
    opcoes = {}
    auto = set(ARUBA_AUTO) if fab == "aruba" else set()
    usadas = []
    for i, cmd in enumerate(cmds, 1):
        for v in API_VAR_RE.findall(cmd):
            if v.lower() in API_RESERVADAS:
                return f"Linha {i}: {{{v}}} é reservado (o equipamento vem no campo \"host\" da chamada).", None
            if v in auto:
                continue
            if v not in usadas:
                usadas.append(v)
        sobra = API_VAR_RE.sub("", cmd)
        if "{" in sobra or "}" in sobra:
            return f"Linha {i}: variável mal escrita. Use {{nome}} com letras, números e _.", None
        if (p := api_cmd_problema(API_VAR_RE.sub("X", cmd), fab)):
            return f"Linha {i} (\"{cmd}\"): {p}.", None
    if fab != "aci" and (b := checar_comandos(API_FAB[fab][2], [API_VAR_RE.sub("X", c) for c in cmds if not (fab == "aruba" and ARUBA_CTX_RE.fullmatch(API_VAR_RE.sub("X", c)))])):
        return b, None
    vin = d.get("variaveis") if isinstance(d.get("variaveis"), dict) else {}
    variaveis = {}
    for v in usadas:
        x = vin.get(v) if isinstance(vin.get(v), dict) else {}
        tipo = x.get("tipo") if x.get("tipo") in API_TIPOS_VAR else "texto"
        ex = str(x.get("exemplo") or "").strip()[:80]
        if ex and not api_valor_ok(tipo, ex):
            return f"O exemplo da variável {{{v}}} não é um {API_TIPOS_VAR[tipo][0].lower()} válido.", None
        variaveis[v] = {"tipo": tipo, "exemplo": ex, "descricao": str(x.get("descricao") or "").strip()[:120]}
    if fab == "aruba" and any(a in API_VAR_RE.findall(c) for c in cmds for a in ARUBA_AUTO):
        macs = [v for v, m in variaveis.items() if m["tipo"] == "mac"]
        if not macs:
            return ("Para usar {md}, {ap} e as outras variáveis da sessão o Phantom localiza o cliente pelo MAC: "
                    "use também uma variável do tipo Endereço MAC (ex.: show user mac {mac})."), None
        var_mac = opc_in.get("var_mac") if opc_in.get("var_mac") in macs else macs[0]
        opcoes["var_mac"] = var_mac
    eh, hosts = api_lista_hosts(d.get("hosts"))
    if eh:
        return eh, None
    if len(hosts) > API_MAX_HOSTS:
        return f"No máximo {API_MAX_HOSTS} equipamentos por API.", None
    host_livre = 1 if d.get("host_livre", True) else 0
    if not hosts and not host_livre and not (fab == "aruba" and os.environ.get("ARUBA_MC_HOST")):
        return "Cadastre pelo menos um equipamento ou deixe a chamada informar o IP.", None
    with closing(conectar()) as c:
        dup = c.execute("SELECT id FROM api_rotas WHERE slug=? AND id<>?", (slug, id_atual or 0)).fetchone()
    if dup:
        return f"Já existe uma API com a rota /api/x/{slug}.", None
    return None, {"slug": slug, "nome": nome, "descricao": str(d.get("descricao") or "").strip()[:300], "fabricante": fab,
                  "comandos": json.dumps(cmds, ensure_ascii=False), "variaveis": json.dumps(variaveis, ensure_ascii=False),
                  "ativo": 1 if d.get("ativo", True) else 0, "hosts": json.dumps(hosts), "host_livre": host_livre,
                  "opcoes": json.dumps(opcoes)}


def api_credenciais(fab_base):
    if fab_base == "aruba" and os.environ.get("ARUBA_USERNAME") and os.environ.get("ARUBA_PASSWORD"):
        return os.environ["ARUBA_USERNAME"], os.environ["ARUBA_PASSWORD"], ""
    if fab_base == "infinera" and os.environ.get("DWDM_USUARIO") and os.environ.get("DWDM_SENHA"):
        return os.environ["DWDM_USUARIO"], os.environ["DWDM_SENHA"], ""
    if fab_base == "f5" and os.environ.get("F5_API_USUARIO") and os.environ.get("F5_API_SENHA"):
        return os.environ["F5_API_USUARIO"], os.environ["F5_API_SENHA"], ""
    u = os.environ.get("API_SSH_USUARIO", "")
    p = os.environ.get("API_SSH_SENHA", "")
    e = os.environ.get("API_SSH_ENABLE", "")
    if u and p:
        return u, p, e
    return credenciais(fab_base)


API_MAX_HOSTS = 50   # por API cadastrada
API_MAX_HOSTS_CHAMADA = 20


def _host_puro_ok(h):
    try:
        ipaddress.ip_address(h); return True
    except ValueError:
        return bool(API_HOST_RE.fullmatch(h)) and not h.startswith("-")


API_HOST_PLACEHOLDER = {"string", "host", "ip", "hostname", "equipamento", "example", "exemplo"}


def api_host_ok(h):
    """IP/nome, opcionalmente com porta SSH: 10.0.0.1:2211, [2001:db8::1]:2211. Retorna normalizado ou None."""
    h = str(h or "").strip()
    if h.lower() in API_HOST_PLACEHOLDER:  # valor de exemplo do Swagger ("string") não é equipamento
        return None
    m = re.fullmatch(r"\[([0-9A-Fa-f:.]+)\]:(\d{1,5})", h) or (re.fullmatch(r"([^:\s]+):(\d{1,5})", h))
    if m:
        base, porta = m.group(1), int(m.group(2))
        if not (1 <= porta <= 65535) or not _host_puro_ok(base):
            return None
        return (f"[{base}]" if ":" in base else base) + (f":{porta}" if porta != 22 else "")
    return h if _host_puro_ok(h) else None


def api_separa_porta(h, porta_padrao=22):
    m = re.fullmatch(r"\[(.+)\]:(\d+)", h) or re.fullmatch(r"([^:]+):(\d+)", h)
    return (m.group(1), int(m.group(2))) if m else (h, porta_padrao)


def api_lista_hosts(bruto):
    """Aceita lista ou texto (vírgula, espaço, ; ou linha). Retorna (erro, [hosts sem repetição])."""
    if bruto in (None, ""):
        return None, []
    itens = bruto if isinstance(bruto, list) else re.split(r"[\s,;]+", str(bruto))
    out = []
    for x in itens:
        x = str(x or "").strip()
        if not x:
            continue
        h = api_host_ok(x)
        if not h:
            return f"Equipamento inválido: \"{x[:60]}\" (use IP ou nome, opcionalmente com a porta: 10.0.0.1:2211).", None
        if h.lower() not in [o.lower() for o in out]:
            out.append(h)
    return None, out


def api_hosts_da_chamada(rota, dados):
    """(erro, [hosts]). "host" (texto ou lista) e/ou "hosts" (lista); sem nada, usa os equipamentos da API."""
    pedidos = []
    for chave in ("hosts", "host"):
        e, lst = api_lista_hosts(dados.get(chave))
        if e:
            return f"Campo \"{chave}\": {e}", None
        pedidos += [h for h in lst if h.lower() not in [p.lower() for p in pedidos]]
    fixos = rota.get("hosts") or []
    if not fixos and rota.get("fabricante") == "aruba" and os.environ.get("ARUBA_MC_HOST"):
        fixos = [os.environ["ARUBA_MC_HOST"].strip()]  # sem IP cadastrado: Conductor do .env
    if not pedidos:
        if not fixos:
            return "Informe o equipamento no campo \"host\" (IP ou nome) ou \"hosts\" (lista).", None
        pedidos = list(fixos)
    elif not rota.get("host_livre", True):
        fora = [h for h in pedidos if h.lower() not in [f.lower() for f in fixos]]
        if fora:
            return "Esta API só aceita os equipamentos cadastrados nela: " + ", ".join(fixos) + f". Recusado: {', '.join(fora)}.", None
    if len(pedidos) > API_MAX_HOSTS_CHAMADA and len(pedidos) > len(fixos):
        return f"No máximo {API_MAX_HOSTS_CHAMADA} equipamentos por chamada.", None
    return None, pedidos


def api_preparar(rota, dados):
    """Valida equipamentos/porta/variáveis e monta os comandos finais. (erro, hosts, porta, cmds)."""
    dados = dados if isinstance(dados, dict) else {}
    err, hosts = api_hosts_da_chamada(rota, dados)
    if err:
        return err, None, None, None
    try:
        porta = int(dados.get("porta") or (443 if rota["fabricante"] == "aci" else 22))
        assert 1 <= porta <= 65535
    except Exception:
        return "\"porta\" inválida.", None, None, None
    valores, faltando = {}, []
    for v, meta in rota["variaveis"].items():
        bruto = dados.get(v)
        if bruto in (None, ""):
            faltando.append(v); continue
        ok = api_valor_ok(meta["tipo"], bruto)
        if ok is None:
            return f"Valor inválido para \"{v}\" (esperado: {API_TIPOS_VAR[meta['tipo']][0]}).", None, None, None
        valores[v] = ok
    if faltando:
        return "Faltam campos na chamada: " + ", ".join(f'"{x}"' for x in faltando) + ".", None, None, None
    cmds = [API_VAR_RE.sub(lambda m: valores.get(m.group(1), m.group(0)), c) for c in rota["comandos"]]
    rota["_valores"] = valores
    fab = rota["fabricante"]
    for c in cmds:  # confere de novo já com os valores (defesa em profundidade)
        if (p := api_cmd_problema(API_VAR_RE.sub("X", c) if fab == "aruba" else c, fab)):
            return f"Comando recusado (\"{c}\"): {p}.", None, None, None
    if fab != "aci" and (b := checar_comandos(API_FAB[fab][2], [c for c in cmds if not (fab == "aruba" and ARUBA_CTX_RE.fullmatch(API_VAR_RE.sub("X", c)))])):
        return b, None, None, None
    return None, hosts, porta, cmds


API_FAST_CLI = os.environ.get("PHANTOM_API_FAST_CLI", "1").strip().lower() not in ("0", "nao", "não", "false", "off")


def api_ssh(fab, host, porta, cmds, cred=None):
    """Uma sessão SSH, todos os comandos. Retorna (resultados, erro_conexao, prompt). cred=(usuario, senha) do analista."""
    label, dtype, base = API_FAB[fab]
    u, p, e = api_credenciais(base)
    if cred:
        u, p = cred
    if not u or not p:
        return [], "Conta SSH de serviço não configurada: defina API_SSH_USUARIO e API_SSH_SENHA no .env.", ""
    from netmiko import ConnectHandler  # import tardio
    # fast_cli=True (padrão do netmiko, igual à API Tech Redes): com False o netmiko usa esperas maiores
    # na preparação da sessão e na leitura — era o que deixava a API bem mais lenta. Só "show", então é seguro.
    params = dict(device_type=dtype, host=host, port=porta, username=u, password=p, timeout=15, auth_timeout=15,
                  banner_timeout=15, conn_timeout=10, fast_cli=API_FAST_CLI)
    if e:
        params["secret"] = e
    res = []
    try:
        with ConnectHandler(**params) as conn:
            if e and dtype.startswith("cisco"):
                conn.enable()
            prompt = conn.base_prompt or ""  # já descoberto na conexão (find_prompt mandava mais um Enter)
            f5_bash = False
            if dtype == "generic":
                prompt = (conn.find_prompt() or "").strip()
                if base == "f5":
                    f5_bash = "(tmos)" not in prompt
                    conn.send_command_timing("stty cols 512" if f5_bash else "modify cli preference pager disabled display-threshold 0",
                                             read_timeout=15, last_read=1)
            for cmd in cmds:
                t0 = time.time()
                try:
                    if f5_bash:
                        saida = dwdm_ler(conn, f"tmsh -q -c '{cmd}' | cat", prompt)
                    elif dtype == "generic":
                        saida = dwdm_ler(conn, cmd, prompt)
                    else:
                        saida = conn.send_command(cmd, read_timeout=90)
                    err = None
                    if ERROS_CLI.search((saida or "")[:400]):
                        err = "O equipamento recusou o comando: " + next((l.strip() for l in saida.splitlines() if ERROS_CLI.search(l)), "erro")[:200]
                    res.append({"command": cmd, "lines": (saida or "").splitlines(), "error": err,
                                "duracao_ms": int((time.time() - t0) * 1000)})
                except Exception as ex:
                    res.append({"command": cmd, "lines": [], "error": f"Erro ao executar comando: {type(ex).__name__}: {str(ex)[:200]}",
                                "duracao_ms": int((time.time() - t0) * 1000)})
        return res, None, prompt
    except Exception as ex:
        detalhe = " ".join(l.strip() for l in str(ex).splitlines() if l.strip())[:300]
        nome = type(ex).__name__
        tipo = "Falha de autenticação" if "Authentication" in nome else "Timeout ao conectar" if "Timeout" in nome else "Erro ao conectar"
        if "protocol banner" in detalhe or "0xff" in detalhe:
            return [], (f"{host}:{porta} não respondeu como SSH (parece telnet/console — no EVE, as portas 32xxx são console). "
                        "Confira a porta SSH do equipamento."), ""
        return [], f"{tipo} em {host}: {detalhe}", ""


def dwdm_ler(conn, cmd, prompt):
    """Roda um comando num CLI sem tipo próprio no netmiko: lê por tempo, passa as páginas "--More--" e tira eco e prompt."""
    saida = conn.send_command_timing(cmd, read_timeout=90, last_read=2, strip_prompt=False, strip_command=False)
    for _ in range(500):  # paginação: manda espaço até o fim
        if not DWDM_MAIS.search(saida[-120:]):
            break
        pag = conn.send_command_timing(" ", read_timeout=30, last_read=1.5, strip_prompt=False, strip_command=False, normalize=False)
        saida = DWDM_MAIS.sub("", saida.rstrip()).rstrip() + "\n" + pag.lstrip(" \r\n\t")
    linhas = [re.sub(r"\x1b\[[0-9;?]*[A-Za-z]", "", l).rstrip() for l in saida.splitlines()]
    if linhas and linhas[0].strip().endswith(cmd.strip()):
        linhas = linhas[1:]
    while linhas and (not linhas[-1].strip() or (prompt and linhas[-1].strip() == prompt)):
        linhas.pop()
    return "\n".join(linhas)


# ---------- Aruba (Mobility Conductor → MD), a partir do aruba_client.py da API Tech Redes
_ARU_IP = re.compile(r"^(?:\d{1,3}\.){3}\d{1,3}$")
_ARU_MAC = re.compile(r"^(?:[0-9a-fA-F]{2}:){5}[0-9a-fA-F]{2}$")
_ARU_MD_RE = re.compile(r"[A-Za-z0-9_.:/\-]{1,80}")
ARUBA_MD_PROMPT = os.environ.get("ARUBA_MD_PROMPT", "[MDC] #")
ARUBA_ENTRAR_MD = os.environ.get("ARUBA_ENTRAR_MD", "md")  # comando que entra no MD depois do "cd <md>"
_aruba_switches = {}  # host -> (quando, {ip: md})


def aruba_linha_usuario(line):
    """Uma linha do "show global-user-table list" → sessão (mesma heurística do aruba_client.py)."""
    t = (line or "").split()
    if len(t) < 6 or not _ARU_IP.match(t[0]) or not _ARU_MAC.match(t[1]):
        return None
    ic = next((i for i in range(3, len(t)) if _ARU_IP.match(t[i])), None)
    if ic is None:
        return None
    dep = t[ic + 1:]
    tipo = ssid = None
    for j, x in enumerate(dep):
        if x.lower() in ("wireless", "wired"):
            tipo, ssid = x, (dep[j + 1] if j + 1 < len(dep) else None)
            break
    macs = [x for x in t if _ARU_MAC.match(x)]
    os_ = t[-2] if t[-1].upper() in ("WIRELESS", "WIRED") and len(t) >= 2 else t[-1]
    return {"client_ip": t[0], "mac": t[1].lower(), "user": t[2], "controller_ip": t[ic],
            "role": dep[0] if len(dep) > 0 else None, "auth_method": dep[1] if len(dep) > 1 else None,
            "ap_name": dep[2] if len(dep) > 2 else None, "connection_type": tipo, "ssid": ssid,
            "bssid": macs[1] if len(macs) > 1 else None, "device_os": os_, "raw_line": line}


def _aruba_switches_map(conn, host):
    q, m = _aruba_switches.get(host, (0, {}))
    if m and time.time() - q < 300:
        return m
    m, ini = {}, False
    for l in conn.send_command("show switches", read_timeout=60).splitlines():
        if l.startswith("IP Address"):
            ini = True; continue
        p = l.split()
        if ini and len(p) >= 5 and p[4].upper() == "MD":
            m[p[0]] = p[2]
    if m:
        _aruba_switches[host] = (time.time(), m)
    return m


def _aruba_ler_ate(conn, cmd, prompt, limite=180.0):
    """Roda depois de trocar de contexto (cd/md) e lê até o prompt novo (o send_command espera o prompt antigo)."""
    try:
        conn.clear_buffer()
    except Exception:
        pass
    conn.write_channel(cmd + "\n")
    out, t0, ult = "", time.monotonic(), time.monotonic()
    while time.monotonic() - t0 < limite:
        ch = conn.read_channel()
        if ch:
            out += ch; ult = time.monotonic()
            if "--More--" in out:
                out = out.replace("--More-- (q) quit (u) pageup (/) search (n) repeat", "").replace("--More--", "")
                conn.write_channel(" "); continue
            if prompt and prompt in out[-800:]:
                break
        elif time.monotonic() - ult >= 0.8:
            conn.write_channel("\n"); time.sleep(0.1)
            out += conn.read_channel() or ""
            break
        time.sleep(0.05)
    linhas = out.replace("\r", "").split("\n")
    if linhas and cmd in linhas[0]:
        linhas = linhas[1:]  # tira o eco do comando
    while linhas and (not linhas[-1].strip() or (prompt and prompt in linhas[-1])):
        linhas.pop()
    return linhas


def _aruba_prompt_atual(conn):
    """Descobre o prompt depois de um cd/md (ex.: "(MD-SP4-01) [MDC] #")."""
    try:
        conn.clear_buffer()
    except Exception:
        pass
    conn.write_channel("\n"); time.sleep(0.4)
    txt = (conn.read_channel() or "").replace("\r", "")
    ult = next((l.strip() for l in reversed(txt.split("\n")) if l.strip()), "")
    return ult if ult.endswith(("#", ">")) else ARUBA_MD_PROMPT


def aruba_rodar(host, porta, cmds, mac):
    """Executa uma API Aruba na ordem escrita. Se algum comando usa {md}/{ap}/… o cliente é localizado antes pelo MAC
    (global-user-table → show switches). cd/md/no paging mudam o contexto; depois deles a leitura vai até o prompt novo.
    Retorna (resultados, erro_conexao, prompt, extra)."""
    u, p, _ = api_credenciais("aruba")
    if not u or not p:
        return [], "Conta SSH da Aruba não configurada: defina ARUBA_USERNAME e ARUBA_PASSWORD no .env.", "", {}
    from netmiko import ConnectHandler
    params = dict(device_type=API_FAB["aruba"][1], host=host, port=porta, username=u, password=p, timeout=15,
                  auth_timeout=15, banner_timeout=15, conn_timeout=10, fast_cli=API_FAST_CLI)
    precisa = any(a in API_VAR_RE.findall(c) for c in cmds for a in ARUBA_AUTO)
    res, extra = [], ({"mac": mac} if precisa else {})
    try:
        with ConnectHandler(**params) as conn:
            prompt = conn.base_prompt or ""
            auto = {}
            if precisa:
                t0 = time.time()
                gut = conn.send_command(f"show global-user-table list | include {mac}", read_timeout=90)
                sess = next((x for x in map(aruba_linha_usuario, gut.splitlines()) if x and x["mac"] == mac), None)
                if not sess:
                    extra.update({"nao_encontrado": True, "erro": f"MAC {mac} não encontrado na global-user-table"})
                    return [], None, prompt, extra
                md = _aruba_switches_map(conn, host).get(sess["controller_ip"]) if any("{md}" in c for c in cmds) else None
                if any("{md}" in c for c in cmds) and (not md or not _ARU_MD_RE.fullmatch(md)):
                    return [], f"Controller {sess['controller_ip']} não encontrada no \"show switches\" do Conductor.", prompt, extra
                auto = {"md": md or "", "controller": sess["controller_ip"], "ip_cliente": sess["client_ip"],
                        "usuario_wifi": sess.get("user") or "", "ssid": sess.get("ssid") or "", "role": sess.get("role") or "",
                        "ap": sess.get("ap_name") or ""}
                extra.update({"controller_ip": sess["controller_ip"], **({"md_name": md} if md else {}),
                              "ap_name": sess.get("ap_name"), "sessao": sess, "localizar_ms": int((time.time() - t0) * 1000)})
            novo_prompt = None  # depois de cd/md o prompt muda
            for cmd in cmds:
                t1 = time.time()
                if "{ap}" in cmd and not auto.get("ap"):  # como no script: tenta o AP na saída do "show ap association"
                    for r in res:
                        if "association" in r["command"]:
                            auto["ap"] = next((l.split()[0] for l in r["lines"] if l.strip().startswith("AP-")), "")
                    extra["ap_name"] = extra.get("ap_name") or auto.get("ap") or None
                final = API_VAR_RE.sub(lambda m: auto.get(m.group(1), m.group(0)) if m.group(1) in ARUBA_AUTO else m.group(0), cmd)
                if API_VAR_RE.search(final) or not re.fullmatch(r"[A-Za-z0-9 _.:/@#,=+|\-]+", final):
                    res.append({"command": final, "lines": [], "error": "Não deu para preencher este comando (valor da sessão vazio ou inválido).", "duracao_ms": 0})
                    continue
                try:
                    if ARUBA_CTX_RE.fullmatch(final):  # cd / md / no paging: não espera prompt (ele muda)
                        espera = 1.2 if re.fullmatch(r"(?i)mdc?", final) else 0.6
                        saida = conn.send_command_timing(final, last_read=espera)
                        if not final.lower().startswith("no"):
                            novo_prompt = ""  # descobre na próxima leitura
                        res.append({"command": final, "lines": [l for l in (saida or "").replace("\r", "").split("\n") if l.strip() and not l.strip().endswith(("#", ">"))],
                                    "error": None, "duracao_ms": int((time.time() - t1) * 1000), "contexto": True})
                        continue
                    if novo_prompt is not None:
                        if not novo_prompt:
                            novo_prompt = _aruba_prompt_atual(conn); extra["prompt_md"] = novo_prompt
                        linhas = _aruba_ler_ate(conn, final, novo_prompt)
                    else:
                        linhas = (conn.send_command(final, read_timeout=90) or "").splitlines()
                    err = None
                    if ERROS_CLI.search("\n".join(linhas[:6])):
                        err = "O equipamento recusou o comando: " + next((l.strip() for l in linhas if ERROS_CLI.search(l)), "erro")[:200]
                    res.append({"command": final, "lines": linhas, "error": err, "duracao_ms": int((time.time() - t1) * 1000)})
                except Exception as ex:
                    res.append({"command": final, "lines": [], "error": f"Erro ao executar comando: {type(ex).__name__}: {str(ex)[:200]}",
                                "duracao_ms": int((time.time() - t1) * 1000)})
        return res, None, prompt, extra
    except Exception as ex:
        detalhe = " ".join(l.strip() for l in str(ex).splitlines() if l.strip())[:300]
        nome = type(ex).__name__
        tipo = "Falha de autenticação" if "Authentication" in nome else "Timeout ao conectar" if "Timeout" in nome else "Erro ao conectar"
        return [], f"{tipo} no Conductor {host}: {detalhe}", "", extra


# ---------- ACI (APIC REST): login com a conta do .env, cookie guardado e reaproveitado, consultas GET
ACI_SESS = {}  # (host, porta) -> (cookie, expira_em)
ACI_MAX_ITENS = 50000


def aci_ssl_ctx():
    if os.environ.get("PHANTOM_ACI_TLS_VERIFICAR", "1").strip().lower() in ("0", "nao", "não", "false", "off"):
        ctx = ssl.create_default_context()
        ctx.check_hostname = False
        ctx.verify_mode = ssl.CERT_NONE
        return ctx
    ca = os.environ.get("PHANTOM_ACI_CA", "").strip()
    return ssl.create_default_context(cafile=ca) if ca else ssl.create_default_context()


def aci_credenciais():
    return (os.environ.get("ACI_USUARIO") or os.environ.get("ACI_USERNAME") or "").strip(), os.environ.get("ACI_SENHA") or os.environ.get("ACI_PASSWORD") or ""


def _aci_http(url, metodo="GET", corpo_b=None, cookie=None, timeout=60):
    """(status, json|None, texto_erro). Nunca levanta por HTTP 4xx/5xx."""
    import urllib.request, urllib.error
    h = {"Accept": "application/json"}
    if corpo_b is not None:
        h["Content-Type"] = "application/json"
    if cookie:
        h["Cookie"] = f"APIC-cookie={cookie}"
    r = urllib.request.Request(url, data=corpo_b, headers=h, method=metodo)
    try:
        with urllib.request.urlopen(r, timeout=timeout, context=aci_ssl_ctx()) as resp:
            b = resp.read()
            return resp.status, json.loads(b or b"{}"), ""
    except urllib.error.HTTPError as ex:
        b = ex.read() or b""
        try:
            d = json.loads(b)
        except ValueError:
            d = None
        msg = ""
        try:
            msg = d["imdata"][0]["error"]["attributes"]["text"]
        except Exception:
            msg = b[:200].decode("utf-8", "replace")
        return ex.code, d, msg


def _aci_erro_rede(ex, host):
    s = str(ex)
    if "CERTIFICATE_VERIFY_FAILED" in s or "certificate verify failed" in s:
        return (f"O certificado do APIC {host} não é confiável para o Phantom. Aponte a CA em PHANTOM_ACI_CA "
                "ou, em último caso, PHANTOM_ACI_TLS_VERIFICAR=0 no .env.")
    if "timed out" in s:
        return f"O APIC {host} não respondeu a tempo."
    if "Connection refused" in s or "Errno 111" in s or "WinError 10061" in s:
        return f"O APIC {host} recusou a conexão (porta fechada ou serviço fora)."
    if "Name or service not known" in s or "getaddrinfo failed" in s or "Errno -2" in s:
        return f"Não consegui resolver o nome {host}."
    if "No route to host" in s or "unreachable" in s.lower():
        return f"Sem rota até o APIC {host}."
    return f"Não consegui falar com o APIC {host}: {s}"


def aci_login(host, porta, forcar=False):
    """Cookie válido (do cache ou login novo). Levanta ValueError com a mensagem para o usuário."""
    chave = (host, porta)
    c = ACI_SESS.get(chave)
    if c and not forcar and c[1] > time.time():
        return c[0]
    u, p = aci_credenciais()
    if not u or not p:
        raise ValueError("Falta a conta do ACI: defina ACI_USUARIO e ACI_SENHA no .env e reinicie o Phantom.")
    corpo_b = json.dumps({"aaaUser": {"attributes": {"name": u, "pwd": p}}}).encode()
    try:
        st, d, msg = _aci_http(f"https://{host}:{porta}/api/aaaLogin.json", "POST", corpo_b, timeout=25)
    except Exception as ex:
        raise ValueError(_aci_erro_rede(ex, host))
    if st != 200:
        if st in (400, 401, 403):
            raise ValueError(f"O APIC {host} recusou o usuário ou a senha do ACI_USUARIO ({msg or st}).")
        raise ValueError(f"Login no APIC {host} falhou (HTTP {st}): {msg}")
    try:
        at = d["imdata"][0]["aaaLogin"]["attributes"]
        tok = at["token"]
        vida = int(at.get("refreshTimeoutSeconds") or 600)
    except Exception:
        raise ValueError(f"Resposta de login inesperada do APIC {host}.")
    ACI_SESS[chave] = (tok, time.time() + max(60, vida - 60))
    return tok


# ---------- ACI › BGP: estado dos peers BGP de cada fabric (mesma lógica do script do SolarWinds "API - ACI BGP Status")
ACI_BGP_TTL = 60  # segundos de cache por fabric: vários analistas olhando não multiplicam as consultas no APIC
_aci_bgp_cache, _aci_bgp_locks, _aci_bgp_ultimo = {}, {}, {}
ACI_BGP_CLASSES = ("/api/node/class/bgpPeerEntry.json", "/api/node/class/bgpPeerP.json", "/api/node/class/bgpPeer.json", "/api/node/class/fabricNode.json")


def aci_fabrics():
    try:
        L = json.loads(cfg().get("aci_fabrics") or "[]")
    except ValueError:
        L = []
    return [f for f in L if isinstance(f, dict) and f.get("id") and f.get("apics")]


def _rx1(pad, txt, padrao="NA"):
    m = re.search(pad, txt or "")
    return m.group(1) if m else padrao


def aci_bgp_montar(entries, cfgs, bgps, nodes):
    """Cruza bgpPeerEntry (estado) com bgpPeerP (configuração), bgpPeer (ASN) e fabricNode (nome), por node e IP do peer."""
    nome_node = {str(n.get("id")): n.get("name") for n in nodes if n.get("id") and n.get("name")}
    cfg_np, cfg_p, bgp_np, bgp_p = {}, {}, {}, {}
    for c in cfgs:
        if not c.get("addr"):
            continue
        ip = c["addr"].split("/")[0]
        dn = c.get("dn") or ""
        node = _rx1(r"paths-(\d+)", dn, None) or _rx1(r"node-(\d+)", dn)
        cfg_np.setdefault(f"{node}|{ip}", []).append(c)
        cfg_p.setdefault(ip, []).append(c)
    for b in bgps:
        if not b.get("addr"):
            continue
        ip = b["addr"].split("/")[0]
        node = _rx1(r"node-(\d+)", b.get("dn"))
        bgp_np.setdefault(f"{node}|{ip}", []).append(b)
        bgp_p.setdefault(ip, []).append(b)
    vazio = lambda v: v if (v is not None and str(v).strip()) else "NA"  # noqa: E731
    peers = []
    for e in entries:
        dn = e.get("dn") or ""
        node = _rx1(r"node-(\d+)", dn)
        ip = (e.get("addr") or "").split("/")[0]
        k = f"{node}|{ip}"
        c = (cfg_np.get(k) or cfg_p.get(ip) or [None])[0]
        b = (bgp_np.get(k) or bgp_p.get(ip) or [None])[0]
        cdn = (c or {}).get("dn") or ""
        st = (e.get("operSt") or "").strip()
        peers.append({
            "pod": _rx1(r"pod-(\d+)", dn), "node": node, "node_nome": nome_node.get(node, "NA"),
            "dominio": _rx1(r"/dom-([^/]+)", dn), "prefixo": _rx1(r"/peer-\[([^\]]+)\]", dn), "peer": _rx1(r"/ent-\[([^\]]+)\]", dn, e.get("addr") or "NA"),
            "ip_local": vazio(e.get("localIp")), "status": st or "NA", "up": st.lower() == "established", "tipo": vazio(e.get("type")), "router_id": vazio(e.get("rtrId")),
            "asn": vazio((b or {}).get("asn")), "nome": vazio((c or {}).get("name")), "alias": vazio((c or {}).get("nameAlias")),
            "descricao": vazio((c or {}).get("descr")), "anotacao": vazio((c or {}).get("annotation")),
            "tenant": _rx1(r"uni/tn-([^/]+)", cdn), "l3out": _rx1(r"/out-([^/]+)", cdn), "node_profile": _rx1(r"/lnodep-([^/]+)", cdn),
            "interface_profile": _rx1(r"/lifp-([^/]+)", cdn), "interface": _rx1(r"/pathep-\[([^\]]+)\]", cdn)})
    peers.sort(key=lambda x: (x["up"], int(x["node"]) if x["node"].isdigit() else 0, x["peer"]))
    return peers


def aci_consultar(f, classes, montar):
    """Tenta os APICs do fabric na ordem (o último que respondeu primeiro) até um responder a todas as classes."""
    porta = int(f.get("porta") or 443)
    apics = [x.strip() for x in str(f.get("apics") or "").split(",") if x.strip()]
    ult = _aci_bgp_ultimo.get(f["id"])
    if ult in apics:
        apics = [ult] + [x for x in apics if x != ult]
    t0, erros = time.time(), []
    for host in apics:
        res, err, _ = aci_rodar(host, porta, classes)
        if err:
            erros.append(err)
            continue
        ruim = next((x for x in res if x.get("error")), None)
        if ruim:
            erros.append(f"{host}: {ruim['error']}")
            continue
        _aci_bgp_ultimo[f["id"]] = host
        return {"id": f["id"], "nome": f["nome"], "apic": host, "itens": montar(*(x["items"] for x in res)), "erro": "", "quando": agora(),
                "duracao_ms": int((time.time() - t0) * 1000)}
    return {"id": f["id"], "nome": f["nome"], "apic": "", "itens": [], "erro": " | ".join(erros) or "Nenhum APIC cadastrado.", "quando": agora(),
            "duracao_ms": int((time.time() - t0) * 1000)}


def aci_cache(tipo, f, ttl, forcar, consulta):
    """Cache por fabric e tipo de consulta; quem chegar junto espera a mesma consulta em vez de abrir outra no APIC."""
    k = (tipo, f["id"])
    lk = _aci_bgp_locks.setdefault(k, threading.Lock())
    with lk:
        c = _aci_bgp_cache.get(k)
        idade = time.time() - c[0] if c else None
        if c and c[2] == (f.get("apics"), f.get("nome"), f.get("porta")) and (idade < ttl and not (forcar and idade > 10)):
            return c[1]
        r = consulta(f)
        _aci_bgp_cache[k] = (time.time(), r, (f.get("apics"), f.get("nome"), f.get("porta")))
        return r


def aci_bgp_fabric(f, forcar=False):
    def q(f):
        r = aci_consultar(f, ACI_BGP_CLASSES, aci_bgp_montar)
        r["peers"] = r.pop("itens")
        return r
    return aci_cache("bgp", f, ACI_BGP_TTL, forcar, q)


# ---------- ACI › Inventário: nodes de cada fabric (mesma lógica do template do SolarWinds "API - ACI Fabric Inventory")
ACI_INV_TTL = 300


def aci_inv_montar(nodes):
    v = lambda x: x if (x is not None and str(x).strip()) else "NA"  # noqa: E731
    L = []
    for n in nodes:
        L.append({"pod": _rx1(r"pod-(\d+)", n.get("dn")), "node": v(n.get("id")), "node_nome": v(n.get("name")), "role": v(n.get("role")), "modelo": v(n.get("model")),
                  "serial": v(n.get("serial")), "endereco": v(n.get("address")), "versao": v(n.get("version")), "fabricante": v(n.get("vendor")),
                  "estado_fabric": v(n.get("fabricSt")), "estado_admin": v(n.get("adSt")), "apic_tipo": v(n.get("apicType")), "node_tipo": v(n.get("nodeType")),
                  "anotacao": v(n.get("annotation")), "mudanca_estado": v(n.get("lastStateModTs")), "modificado": v(n.get("modTs"))})
    ordem = {"controller": 0, "spine": 1, "leaf": 2}
    L.sort(key=lambda x: (ordem.get(x["role"], 3), int(x["node"]) if x["node"].isdigit() else 0))
    return L


def aci_inv_fabric(f, forcar=False):
    def q(f):
        r = aci_consultar(f, ("/api/node/class/fabricNode.json",), aci_inv_montar)
        r["nodes"] = r.pop("itens")
        if r.get("apic") and not r.get("erro") and r["nodes"]:
            try:
                aci_inv_registrar(f, r["nodes"])
            except Exception as ex:
                print(f"[aci] mudanças do inventário ({f.get('nome')}): {ex}", flush=True)
        return r
    return aci_cache("inv", f, ACI_INV_TTL, forcar, q)


# ---------- ACI › Inventário: mudanças recentes (compara cada coleta com a foto anterior e grava só o que mudou)
ACI_MUD_RETENCAO_DIAS = 730
ACI_MUD_CONFIRMA = 2  # estado novo e node sumido só contam depois de 2 coletas seguidas (evita oscilação)
_aci_mud_lock = threading.Lock()
_aci_mud_ok = False


def _aci_mud_tabelas(c):
    global _aci_mud_ok
    if _aci_mud_ok:
        return
    c.execute("CREATE TABLE IF NOT EXISTS aci_inv_foto(fid TEXT NOT NULL, node TEXT NOT NULL, nome TEXT, modelo TEXT, serial TEXT, versao TEXT, estado TEXT, "
              "pend_estado TEXT DEFAULT '', pend_n INTEGER DEFAULT 0, ausente_n INTEGER DEFAULT 0, PRIMARY KEY(fid, node))")
    c.execute("CREATE TABLE IF NOT EXISTS aci_inv_mudancas(id INTEGER PRIMARY KEY, quando TEXT NOT NULL, fid TEXT, fabric TEXT, node TEXT, nome TEXT, role TEXT, "
              "tipo TEXT NOT NULL, antes TEXT, depois TEXT)")
    c.execute("CREATE INDEX IF NOT EXISTS ix_aci_mud_quando ON aci_inv_mudancas(quando)")
    _aci_mud_ok = True


def aci_inv_registrar(f, nodes):
    fid, fab, quando = f["id"], f.get("nome") or "", agora()
    with _aci_mud_lock, closing(conectar()) as c, c:
        _aci_mud_tabelas(c)
        foto = {r["node"]: dict(r) for r in c.execute("SELECT * FROM aci_inv_foto WHERE fid=?", (fid,))}
        atual = {n["node"]: n for n in nodes if n.get("node") not in (None, "", "NA")}
        ev = []
        add = lambda n, tipo, antes, depois: ev.append((quando, fid, fab, n.get("node"), n.get("node_nome") or n.get("nome"), n.get("role") or "", tipo, antes, depois))  # noqa: E731
        base = not foto  # primeira coleta do fabric: só guarda a foto, sem eventos
        for k, n in atual.items():
            v = (n.get("node_nome"), n.get("modelo"), n.get("serial"), n.get("versao"), n.get("estado_fabric"))
            o = foto.get(k)
            if not o:
                if not base:
                    add(n, "novo", "", f"{n.get('modelo')} · {n.get('serial')}")
                c.execute("INSERT OR REPLACE INTO aci_inv_foto(fid, node, nome, modelo, serial, versao, estado) VALUES(?,?,?,?,?,?,?)", (fid, k, *v))
                continue
            if o["serial"] != n.get("serial"):
                add(n, "rma", o["serial"], n.get("serial"))
            if o["versao"] != n.get("versao"):
                add(n, "versao", o["versao"], n.get("versao"))
            if o["modelo"] != n.get("modelo"):
                add(n, "modelo", o["modelo"], n.get("modelo"))
            if o["nome"] != n.get("node_nome"):
                add(n, "nome", o["nome"], n.get("node_nome"))
            estado, pend, pn = o["estado"], o["pend_estado"] or "", o["pend_n"] or 0
            novo = n.get("estado_fabric")
            if novo == estado:
                pend, pn = "", 0
            else:
                pn = pn + 1 if pend == novo else 1
                pend = novo
                if pn >= ACI_MUD_CONFIRMA:
                    add(n, "estado", estado, novo)
                    estado, pend, pn = novo, "", 0
            c.execute("UPDATE aci_inv_foto SET nome=?, modelo=?, serial=?, versao=?, estado=?, pend_estado=?, pend_n=?, ausente_n=0 WHERE fid=? AND node=?",
                      (n.get("node_nome"), n.get("modelo"), n.get("serial"), n.get("versao"), estado, pend, pn, fid, k))
        for k, o in foto.items():
            if k in atual:
                continue
            if (o["ausente_n"] or 0) + 1 >= ACI_MUD_CONFIRMA:
                ev.append((quando, fid, fab, k, o["nome"], "", "removido", f"{o['modelo']} · {o['serial']}", ""))
                c.execute("DELETE FROM aci_inv_foto WHERE fid=? AND node=?", (fid, k))
            else:
                c.execute("UPDATE aci_inv_foto SET ausente_n=ausente_n+1 WHERE fid=? AND node=?", (fid, k))
        if ev:
            c.executemany("INSERT INTO aci_inv_mudancas(quando, fid, fabric, node, nome, role, tipo, antes, depois) VALUES(?,?,?,?,?,?,?,?,?)", ev)
        lim = (datetime.now(FUSO) - timedelta(days=ACI_MUD_RETENCAO_DIAS)).strftime("%Y-%m-%d %H:%M:%S")
        c.execute("DELETE FROM aci_inv_mudancas WHERE quando < ?", (lim,))


_aci_if_bg = {}


def trabalhador_aci_inv():
    """Coleta o inventário de cada fabric no intervalo do cache, mesmo sem ninguém na tela, para o histórico de mudanças não ter buracos."""
    time.sleep(45)
    while True:
        try:
            fabs = aci_fabrics()
            if not all(aci_credenciais()):
                batida("aci-inventario", "sem conta do ACI")
            elif not fabs:
                batida("aci-inventario", "nenhum fabric cadastrado")
            else:
                R = [aci_inv_fabric(f) for f in fabs]
                if time.time() - _aci_if_bg.get("t", 0) >= ACI_IF_FOTO_S:  # contadores das interfaces: uma coleta por hora basta para as 24 h
                    _aci_if_bg["t"] = time.time()
                    for f in fabs:
                        aci_if_fabric(f)
                batida("aci-inventario", " · ".join(f"{r['nome']} {'ok' if not r.get('erro') else 'falhou'}" for r in R))
        except Exception as ex:
            print(f"[aci] coleta do inventário: {ex}", flush=True)
        time.sleep(ACI_INV_TTL + 5)


async def aci_mudancas_api(req):
    fid, tipo = req.query_params.get("id") or "", req.query_params.get("tipo") or ""
    try:
        lim = max(1, min(2000, int(req.query_params.get("limite") or 200)))
    except ValueError:
        lim = 200
    w, a = [], []
    if fid:
        w.append("fid=?"); a.append(fid)
    if tipo:
        w.append("tipo=?"); a.append(tipo)

    def q():
        with closing(conectar()) as c:
            _aci_mud_tabelas(c)
            L = [dict(r) for r in c.execute(f"SELECT * FROM aci_inv_mudancas {'WHERE ' + ' AND '.join(w) if w else ''} ORDER BY quando DESC, id DESC LIMIT ?", (*a, lim))]
            tot = c.execute("SELECT COUNT(*) FROM aci_inv_mudancas").fetchone()[0]
            desde = (c.execute("SELECT MIN(quando) FROM aci_inv_mudancas").fetchone()[0] or "")
            return L, tot, desde
    L, tot, desde = await run_in_threadpool(q)
    return j({"ok": True, "mudancas": L, "total": tot, "desde": desde, "retencao_dias": ACI_MUD_RETENCAO_DIAS})


# ---------- ACI › Transceivers (mesma lógica do template do SolarWinds "API - ACI Fabric Transceivers")
ACI_TRX_CLASSES = ("/api/node/class/fabricNode.json", "/api/node/class/l1PhysIf.json", "/api/node/class/ethpmPhysIf.json", "/api/node/class/ethpmFcot.json")


def _aci_porta(dn):
    """Interface entre 'phys-[' e ']' no DN, como o script faz."""
    i = (dn or "").find("phys-[")
    if i < 0:
        return "NA"
    k = dn.find("]", i + 6)
    return dn[i + 6:k].strip() if k > i + 6 else "NA"


def aci_trx_montar(nodes, l1s, ethpms, fcots):
    v = lambda x: x if (x is not None and str(x).strip()) else "NA"  # noqa: E731
    nome = {str(n.get("id")).strip(): str(n.get("name")).strip() for n in nodes if n.get("id") and n.get("name")}
    l1 = {}
    for x in l1s:
        node, iface = _rx1(r"node-([0-9]+)", x.get("dn")), str(x.get("id") or "").strip()
        if node != "NA" and iface:
            l1[f"{node}|{iface}"] = (v(x.get("adminSt")), v(str(x.get("descr") or "").replace("|", "/")))
    oper = {}
    for x in ethpms:
        node, iface = _rx1(r"node-([0-9]+)", x.get("dn")), _aci_porta(x.get("dn"))
        if node != "NA" and iface != "NA":
            oper[f"{node}|{iface}"] = v(x.get("operSt"))
    L = []
    for f in fcots:
        if str(f.get("state") or "") != "inserted":  # só SFP realmente inserida
            continue
        dn = f.get("dn") or ""
        node, iface = _rx1(r"node-([0-9]+)", dn), _aci_porta(dn)
        k = f"{node}|{iface}"
        adm, desc = l1.get(k, ("NA", "NA"))
        L.append({"pod": _rx1(r"pod-([0-9]+)", dn), "node": node, "node_nome": nome.get(node, "NA"), "interface": iface, "descricao": desc,
                  "admin": adm, "oper": oper.get(k, "NA"), "estado_sfp": "inserted", "tipo": v(f.get("actualType")),
                  "pid": v(f.get("guiCiscoEID")) if str(f.get("guiCiscoEID") or "").strip() else v(f.get("guiCiscoPID")), "serial": v(f.get("guiSN")),
                  "tipo_nome": v(f.get("typeName"))})
    num = lambda t: [int(x) if x.isdigit() else x for x in re.split(r"(\d+)", t)]  # noqa: E731
    L.sort(key=lambda x: (int(x["node"]) if x["node"].isdigit() else 0, num(x["interface"])))
    return L


ACI_DOM_CLASSES = {"ethpmDOMRxPwrStats": "rx", "ethpmDOMTxPwrStats": "tx", "ethpmDOMTempStats": "temp"}


def _aci_f(v):
    try:
        return float(v)
    except (TypeError, ValueError):
        return None


def aci_dom_ler(x):
    """Um objeto domstats (já em dBm ou °C): valores e limites de cada lane, e a pior situação entre elas."""
    try:
        lanes = max(1, min(8, int(x.get("lanes") or 1)))
    except ValueError:
        lanes = 1
    L, pior = [], (0, None)
    for k in range(1, lanes + 1):
        sx = "" if k == 1 else str(k)
        val = _aci_f(x.get("value" + sx))
        lim = {c: _aci_f(x.get(c + sx)) for c in ("loAlarm", "loWarn", "hiWarn", "hiAlarm")}
        if val is None:
            continue
        st = 0
        if lim["loAlarm"] is not None and lim["hiAlarm"] is not None and (lim["loAlarm"] or lim["hiAlarm"]) and (val < lim["loAlarm"] or val > lim["hiAlarm"]):
            st = 2
        elif lim["loWarn"] is not None and lim["hiWarn"] is not None and (lim["loWarn"] or lim["hiWarn"]) and (val < lim["loWarn"] or val > lim["hiWarn"]):
            st = 1
        L.append({"lane": k, "valor": round(val, 2), "st": st, **{c: (round(v, 2) if v is not None else None) for c, v in lim.items()}})
        if st > pior[0] or pior[1] is None:
            pior = (st, L[-1]) if st >= pior[0] else pior
    alerta = str(x.get("alert") or "none")
    if alerta not in ("", "none") and pior[0] == 0:  # o próprio APIC marcou alerta
        pior = (2 if "alarm" in alerta else 1, pior[1])
    return {"lanes": L, "st": pior[0], "pior": pior[1], "alerta": alerta}


def aci_dom_mapa(res):
    """Junta rx/tx/temp por node|interface. Classe que o APIC não tiver só fica de fora."""
    M = {}
    for x in res:
        if x.get("error"):
            continue
        nome = next((c for c in ACI_DOM_CLASSES if c in x.get("command", "")), None)
        if not nome:
            continue
        for it in x["items"]:
            dn = it.get("dn") or ""
            node, iface = _rx1(r"node-([0-9]+)", dn), _aci_porta(dn)
            if node != "NA" and iface != "NA":
                M.setdefault(f"{node}|{iface}", {})[ACI_DOM_CLASSES[nome]] = aci_dom_ler(it)
    return M


def aci_trx_fabric(f, forcar=False):
    def q(f):
        r = aci_consultar(f, ACI_TRX_CLASSES, aci_trx_montar)
        r["trx"] = r.pop("itens")
        r["dom_ok"] = False
        if not r["erro"] and r["trx"]:  # DOM numa segunda etapa: se o APIC não tiver as classes, a tela continua sem os dBm
            res, err, _ = aci_rodar(r["apic"], int(f.get("porta") or 443), tuple(f"/api/node/class/{c}.json" for c in ACI_DOM_CLASSES))
            if not err:
                M = aci_dom_mapa(res)
                r["dom_ok"] = bool(M)
                for t in r["trx"]:
                    d = M.get(f"{t['node']}|{t['interface']}") or {}
                    for k in ("rx", "tx", "temp"):
                        o = d.get(k)
                        val = o["pior"]["valor"] if o and o["pior"] else None
                        t[k] = f"{val:.2f}" if val is not None else "NA"
                        t[k + "_st"] = o["st"] if o else -1
                        t[k + "_lanes"] = o["lanes"] if o else []
                    sts = [t[k + "_st"] for k in ("rx", "tx", "temp")]
                    t["dom"] = "NA" if max(sts) < 0 else ("alarm" if 2 in sts else "warning" if 1 in sts else "ok")
        return r
    return aci_cache("trx", f, ACI_INV_TTL, forcar, q)


async def aci_trx_api(req):
    f = next((x for x in aci_fabrics() if x["id"] == req.query_params.get("id")), None)
    if not f:
        return erro("Fabric não encontrado.", 404)
    return j({"ok": True, "fabric": await run_in_threadpool(aci_trx_fabric, f, req.query_params.get("forcar") == "1"), "ttl": ACI_INV_TTL})


# ---------- ACI › Interfaces (mesma lógica do template do SolarWinds "API - ACI Interfaces status")
ACI_IF_CLASSES = tuple(f"/api/node/class/{c}.json" for c in ("fabricNode", "l1PhysIf", "ethpmPhysIf", "ethpmFcot", "lldpAdjEp", "cdpAdjEp", "infraRsAccBaseGrp",
                                                               "infraPortBlk", "pcAggrIf", "vpcRsVpcConf", "vpcIf", "rmonIfIn", "rmonIfOut", "rmonEtherStats", "fvCEp"))


def _aci_entre(txt, ini, fim, salto=None):
    """Texto entre 'ini' e o próximo 'fim' (como os IndexOf/Substring do script); '' se não achar."""
    txt = txt or ""
    i = txt.find(ini)
    if i < 0:
        return ""
    i += salto if salto is not None else len(ini)
    k = txt.find(fim, i)
    return txt[i:k] if k > i else ""


def _aci_vlans_modo(binds):
    """VLANs em ordem numérica, sem repetir, e o modo como o script decide (regular = trunk, native = trunk-native, untagged = access)."""
    vl = sorted({b[0] for b in binds}, key=lambda x: int(x) if x.isdigit() else 999999)
    modos = {b[1] for b in binds if b[1]}
    modo = "trunk" if "regular" in modos else "trunk-native" if "native" in modos else "access" if "untagged" in modos else None
    return (",".join(vl) if vl else "NA"), modo


def aci_if_montar(nodes, l1s, ethpms, fcots, lldps, cdps, accbase, portblks, pcs, vpcrels, vpcs, rx_in, rx_out, ether, ceps, paths):
    nv = lambda x: x if (x is not None and str(x).strip()) else "NA"  # noqa: E731
    n_ = lambda dn: _rx1(r"node-([0-9]+)", dn)  # noqa: E731
    nome, dev_node = {}, {}
    for n in nodes:
        i, nm = str(n.get("id") or "").strip(), str(n.get("name") or "").strip()
        if i and nm:
            nome[i], dev_node[nm] = nm, i
    l1 = {}
    for x in l1s:
        node, iface = n_(x.get("dn")), str(x.get("id") or "").strip()
        if node != "NA" and iface:
            l1[f"{node}|{iface}"] = {"node": node, "iface": iface, "desc": nv(x.get("descr")).replace("|", "/"), "admin": nv(x.get("adminSt")), "modo": nv(x.get("mode"))}
    oper = {}
    for x in ethpms:
        node, iface = n_(x.get("dn")), _aci_entre(x.get("dn"), "/phys-[", "]", 7).strip()
        if node != "NA" and iface:
            oper[f"{node}|{iface}"] = (nv(x.get("operSt")), nv(x.get("operSpeed")), str(x.get("resetCtr") or "").strip() or "0", nv(x.get("lastLinkStChg")))
    trx = {}
    for x in fcots:
        if str(x.get("state") or "") != "inserted":
            continue
        node, iface = n_(x.get("dn")), _aci_entre(x.get("dn"), "/phys-[", "]", 7).strip()
        if node != "NA" and iface:
            trx[f"{node}|{iface}"] = nv(x.get("guiCiscoEID")) if str(x.get("guiCiscoEID") or "").strip() else nv(x.get("guiCiscoPID"))
    def vizinhos(itens, montar):
        m = {}
        for x in itens:
            node, iface = n_(x.get("dn")), _rx1(r"/if-\[([^\]]+)\]", x.get("dn"))
            if node == "NA" or iface == "NA":
                continue
            v = montar(x).replace("|", "/").strip()
            lst = m.setdefault(f"{node}|{iface}", [])
            if v != "NA" and v not in lst:
                lst.append(v)
        return m
    def lldp_txt(x):
        sn = nv(x.get("sysName"))
        ch = nv(x.get("chassisIdV")) if str(x.get("chassisIdV") or "") != "unspecified" else "NA"
        return f"{sn} {ch}" if sn != "NA" and ch != "NA" else sn if sn != "NA" else ch
    def cdp_txt(x):
        g = lambda k: nv(x.get(k)) if str(x.get(k) or "") != "unspecified" else "NA"  # noqa: E731
        partes = [v for v in (g("sysName"), g("portId"), g("platId")) if v != "NA"] + ([f"MTU={g('mtu')}"] if g("mtu") != "NA" else [])
        return " ".join(partes) or "NA"
    lldp, cdp = vizinhos(lldps, lldp_txt), vizinhos(cdps, cdp_txt)
    sel_pol = {}
    for x in accbase:
        dn, tdn = str(x.get("dn") or ""), str(x.get("tDn") or "")
        if dn and tdn:
            sd = re.sub(r"/rsaccBaseGrp$", "", dn)
            if sd:
                sel_pol[sd] = tdn.replace("|", "/").strip()
    polg = {}
    for x in portblks:
        dn = str(x.get("dn") or "")
        sd = re.sub(r"/portblk-[^/]+$", "", dn)
        if not dn or sd not in sel_pol:
            continue
        m = re.search(r"uni/infra/accportprof-(.+?)/hports-", sd)
        node = dev_node.get(m.group(1)) if m else None  # o perfil de interface tem o nome do equipamento
        if not node:
            continue
        try:
            c1, c2, p1, p2 = (int(str(x.get(k))) for k in ("fromCard", "toCard", "fromPort", "toPort"))
        except (TypeError, ValueError):
            continue
        for c in range(c1, c2 + 1):
            for pp in range(p1, p2 + 1):
                lst = polg.setdefault(f"{node}|eth{c}/{pp}", [])
                if sel_pol[sd] not in lst:
                    lst.append(sel_pol[sd])
    pcm = {}
    for x in pcs:
        node, poid, fop = n_(x.get("dn")), str(x.get("id") or ""), str(x.get("fop") or "")
        if node != "NA" and poid.strip() and fop.strip():
            for mb in fop.split(","):
                if mb.strip():
                    pcm[f"{node}|{mb.strip()}"] = {"po": poid, "nome": str(x.get("name") or "")}
    vrel = {}
    for x in vpcrels:
        dn, tdn = str(x.get("dn") or ""), str(x.get("tDn") or "")
        node, poid = n_(dn), _aci_entre(tdn, "aggr-[", "]", 6) or "NA"
        i = dn.find("/if-")
        vid = "NA"
        if i >= 0:
            k = dn.find("/", i + 4)
            vid = dn[i + 4:k] if k > i + 4 else dn[i + 4:]
        if node != "NA" and poid != "NA" and vid and vid != "NA":
            vrel[f"{node}|{poid}"] = vid
    vpcm = {}
    for x in vpcs:
        node, vid = n_(x.get("dn")), str(x.get("id") or "")
        if node != "NA" and vid.strip():
            vpcm[f"{node}|{vid}"] = {"acesso": re.sub(r"^vlan-", "", nv(x.get("cfgdAccessVlan"))), "trunk": nv(x.get("cfgdTrunkVlans")), "cfgd": nv(x.get("cfgdVlans"))}
    binds = {}
    for x in paths:
        tdn, enc = str(x.get("tDn") or ""), str(x.get("encap") or "")
        if not tdn or not enc:
            continue
        modo = str(x.get("mode") or "") or "regular"
        i = tdn.find("/paths-")
        if i < 0:
            continue
        k = tdn.find("/", i + 7)
        if k <= i + 7:
            continue
        pnode, pnome = tdn[i + 7:k], _aci_entre(tdn, "pathep-[", "]", 8)
        if not pnome:
            continue
        vl = enc[5:] if enc.startswith("vlan-") else "NA"
        if not vl or vl in ("NA", "unknown"):
            continue
        lst = binds.setdefault(f"{pnode}|{pnome}", [])
        if (vl, modo) not in lst:
            lst.append((vl, modo))
    def contadores(itens, campos):
        m = {}
        for x in itens:
            node, iface = n_(x.get("dn")), _aci_entre(x.get("dn"), "/phys-[", "]", 7)
            if node != "NA" and iface:
                m[f"{node}|{iface}"] = tuple(str(x.get(c) or "").strip() or "0" for c in campos)
        return m
    rin, rout, eth = contadores(rx_in, ("errors", "discards")), contadores(rx_out, ("errors", "discards")), contadores(ether, ("cRCAlignErrors", "dropEvents"))
    macs = {}
    for x in ceps:
        pth, mac = str(x.get("fabricPathDn") or ""), str(x.get("mac") or "")
        if pth.strip() and mac.strip():
            node, iface = _rx1(r"paths-([0-9]+)", pth), _aci_entre(pth, "pathep-[", "]", 8)
            if node != "NA" and iface:
                lst = macs.setdefault(f"{node}|{iface}", [])
                if mac not in lst:
                    lst.append(mac)
    L = []
    for k, x in l1.items():
        node, iface = x["node"], x["iface"]
        op, vel, resets, ult_mud = oper.get(k, ("NA", "NA", "0", "NA"))
        t = "sfpAbsent" if k not in trx else (trx[k] if trx[k] != "NA" else "sfpPresent")
        vlan, modo = "NA", x["modo"]
        if k in binds:  # binding direto da porta em EPG
            vlan, m = _aci_vlans_modo(binds[k])
            modo = m or modo
        elif k in pcm:  # membro de port-channel / vPC
            pc = pcm[k]
            rk = f"{node}|{pc['po']}"
            if rk in vrel:
                v = vpcm.get(f"{node}|{vrel[rk]}")
                if v:
                    if v["acesso"] not in ("NA", "unknown") and v["acesso"].strip():
                        modo, vlan = "access", v["acesso"]
                    elif v["trunk"] != "NA":
                        modo, vlan = "trunk", v["trunk"]
                    elif v["cfgd"] != "NA":
                        vlan = v["cfgd"]
            elif f"{node}|{pc['nome']}" in binds:
                vlan, m = _aci_vlans_modo(binds[f"{node}|{pc['nome']}"])
                modo = m or modo
            if vlan == "NA" and f"{node}|{pc['po']}" in binds:
                vlan, m = _aci_vlans_modo(binds[f"{node}|{pc['po']}"])
                modo = m or modo
        rxe, rxd = rin.get(k, ("0", "0"))
        txe, txd = rout.get(k, ("0", "0"))
        crc, drop = eth.get(k, ("0", "0"))
        L.append({"device": nome.get(node, "NA"), "node": node, "interface": iface, "descricao": x["desc"], "mac": ",".join(sorted(macs.get(k, []))) or "NA",
                  "admin": x["admin"], "oper": op, "modo": modo, "vlan": vlan.replace("|", "/"), "policy": ";".join(sorted(set(polg.get(k, [])))) or "NA",
                  "trx": t.replace("|", "/"), "velocidade": vel, "rx_err": rxe, "tx_err": txe, "rx_desc": rxd, "tx_desc": txd, "drop": drop, "crc": crc, "resets": resets, "ult_mud": ult_mud,
                  "lldp": ";".join(sorted(lldp.get(k, []))) or "NA", "cdp": ";".join(sorted(cdp.get(k, []))) or "NA"})
    num = lambda t: [int(a) if a.isdigit() else a for a in re.split(r"(\d+)", t)]  # noqa: E731
    L.sort(key=lambda x: (int(x["node"]) if x["node"].isdigit() else 0, num(x["interface"])))
    return L


def aci_if_consultar(f):
    """Duas etapas: as 15 classes gerais e, depois, o fvRsPathAtt filtrado por node (como o script faz, para não puxar tudo de uma vez)."""
    def montar(*listas):
        return list(listas)
    r = aci_consultar(f, ACI_IF_CLASSES, montar)
    if r["erro"]:
        r["ifs"] = r.pop("itens")
        return r
    listas = r.pop("itens")
    nos = sorted({_rx1(r"node-([0-9]+)", x.get("dn")) for x in listas[1]} - {"NA"}, key=lambda x: int(x))
    import urllib.parse
    cmds = [f"/api/node/class/fvRsPathAtt.json?query-target-filter=" + urllib.parse.quote(f'wcard(fvRsPathAtt.tDn,"paths-{n}/")', safe="") for n in nos]
    paths = []
    if cmds:
        res, err, _ = aci_rodar(r["apic"], int(f.get("porta") or 443), cmds)
        for x in res:  # falha num node é ignorada, como no script
            if not x.get("error"):
                paths.extend(x["items"])
    r["ifs"] = aci_if_montar(*listas, paths)
    return r


def aci_if_fabric(f, forcar=False):
    def q(f):
        r = aci_if_consultar(f)
        if r.get("apic") and not r.get("erro") and r.get("ifs"):
            try:
                aci_if_registrar(f, r["ifs"])
            except Exception as ex:
                print(f"[aci] contadores das interfaces ({f.get('nome')}): {ex}", flush=True)
        return r
    return aci_cache("if", f, ACI_INV_TTL, forcar, q)


# ---------- ACI › Interfaces: contadores das últimas 24h (os do APIC são acumulados; guardamos uma foto por hora e subtraímos)
ACI_IF_CONT = ("crc", "rx_err", "tx_err", "rx_desc", "tx_desc", "drop", "resets")
ACI_IF_FOTO_S = 3600  # uma foto por hora por fabric
_aci_if_ok = False
_aci_if_lock = threading.Lock()


def _aci_if_tabelas(c):
    global _aci_if_ok
    if _aci_if_ok:
        return
    c.execute("CREATE TABLE IF NOT EXISTS aci_if_foto(fid TEXT NOT NULL, quando TEXT NOT NULL, PRIMARY KEY(fid, quando))")
    c.execute("CREATE TABLE IF NOT EXISTS aci_if_cont(fid TEXT NOT NULL, quando TEXT NOT NULL, node TEXT NOT NULL, iface TEXT NOT NULL, "
              + ", ".join(f"c_{k} INTEGER DEFAULT 0" for k in ACI_IF_CONT) + ", PRIMARY KEY(fid, quando, node, iface))")
    _aci_if_ok = True


def _aci_int(v):
    try:
        return int(float(v))
    except (TypeError, ValueError):
        return 0


def aci_if_registrar(f, ifs):
    """Grava a foto da hora (só interfaces com algum contador acima de zero, para o banco ficar pequeno) e apaga as de mais de 26 h."""
    fid = f["id"]
    agora_dt = datetime.now(FUSO)
    with _aci_if_lock, closing(conectar()) as c, c:
        _aci_if_tabelas(c)
        ult = c.execute("SELECT MAX(quando) FROM aci_if_foto WHERE fid=?", (fid,)).fetchone()[0]
        if ult and (agora_dt - datetime.strptime(ult, "%Y-%m-%d %H:%M:%S").replace(tzinfo=FUSO)).total_seconds() < ACI_IF_FOTO_S - 60:
            return
        q = agora_dt.strftime("%Y-%m-%d %H:%M:%S")
        c.execute("INSERT OR IGNORE INTO aci_if_foto(fid, quando) VALUES(?,?)", (fid, q))
        linhas = []
        for t in ifs:
            v = [_aci_int(t.get(k)) for k in ACI_IF_CONT]
            if any(v):
                linhas.append((fid, q, t.get("node"), t.get("interface"), *v))
        c.executemany(f"INSERT OR REPLACE INTO aci_if_cont(fid, quando, node, iface, {', '.join('c_' + k for k in ACI_IF_CONT)}) VALUES({', '.join('?' * (4 + len(ACI_IF_CONT)))})", linhas)
        lim = (agora_dt - timedelta(hours=26)).strftime("%Y-%m-%d %H:%M:%S")
        c.execute("DELETE FROM aci_if_cont WHERE fid=? AND quando < ?", (fid, lim))
        c.execute("DELETE FROM aci_if_foto WHERE fid=? AND quando < ?", (fid, lim))


def aci_if_24h(f, ifs):
    """Quanto cada contador subiu desde a foto de ~24 h atrás (ou a mais antiga que houver). Contador zerado no meio conta o valor atual."""
    fid = f["id"]
    alvo = (datetime.now(FUSO) - timedelta(hours=24)).strftime("%Y-%m-%d %H:%M:%S")
    with closing(conectar()) as c:
        _aci_if_tabelas(c)
        base = c.execute("SELECT MAX(quando) FROM aci_if_foto WHERE fid=? AND quando <= ?", (fid, alvo)).fetchone()[0] \
            or c.execute("SELECT MIN(quando) FROM aci_if_foto WHERE fid=?", (fid,)).fetchone()[0]
        if not base:
            return None, {}
        ant = {(r["node"], r["iface"]): r for r in c.execute("SELECT * FROM aci_if_cont WHERE fid=? AND quando=?", (fid, base))}
    D = {}
    for t in ifs:
        o = ant.get((t.get("node"), t.get("interface")))
        d = {}
        for k in ACI_IF_CONT:
            v = _aci_int(t.get(k))
            a = o["c_" + k] if o else 0
            d[k] = v - a if v >= a else v
        if any(d.values()):
            D[f"{t.get('node')}|{t.get('interface')}"] = d
    return base, D


async def aci_if_24h_api(req):
    f = next((x for x in aci_fabrics() if x["id"] == req.query_params.get("id")), None)
    if not f:
        return erro("Fabric não encontrado.", 404)

    def q():
        r = aci_if_fabric(f)
        if r.get("erro") or not r.get("ifs"):
            return None, {}
        return aci_if_24h(f, r["ifs"])
    base, D = await run_in_threadpool(q)
    return j({"ok": True, "desde": base or "", "delta": D})


async def aci_if_api(req):
    f = next((x for x in aci_fabrics() if x["id"] == req.query_params.get("id")), None)
    if not f:
        return erro("Fabric não encontrado.", 404)
    return j({"ok": True, "fabric": await run_in_threadpool(aci_if_fabric, f, req.query_params.get("forcar") == "1"), "ttl": ACI_INV_TTL})


# ---------- ACI › System Health (mesma lógica do template do SolarWinds "API - ACI System Health": uma linha por device)
ACI_SAUDE_CLASSES = tuple(f"/api/node/class/{c}.json" for c in ("topSystem", "procSysCPU5min", "procSysMem5min", "procEntity", "eqptCh", "eqptPsu", "eqptFan",
                                                                   "eqptSensor", "eqptTemp15min"))
ACI_SAUDE_TEMPS = (("Inlet", "inlet"), ("Outlet", "outlet"), ("CPU", "cpu_temp"), ("ASIC", "asic"), ("VRM", "vrm"), ("DIMM", "dimm"), ("PCH", "pch"))


def _aci_limpo(v, padrao="NA"):
    """Clean-Value do script: vazio, unspecified e unknown viram NA; '|' vira '/'."""
    v = str(v if v is not None else "").strip()
    return padrao if not v or v in ("unspecified", "unknown") else v.replace("|", "/")


def _aci_num(v):
    try:
        return float(str(v).strip()) if str(v).strip() not in ("", "NA") else None
    except ValueError:
        return None


def _aci_fmt(v, casas=2):
    """'0.##' do PowerShell: até duas casas, sem zeros à direita."""
    return f"{v:.{casas}f}".rstrip("0").rstrip(".") if casas else str(int(v))


def _aci_termico(s):
    """OK / MINOR / MAJOR; limite igual a 0 conta como não configurado."""
    cur, mi, ma = _aci_num(s["atual"]), _aci_num(s["minor"]), _aci_num(s["major"])
    if cur is None:
        return "NA"
    if ma is not None and ma > 0 and cur >= ma:
        return "MAJOR"
    if mi is not None and mi > 0 and cur >= mi:
        return "MINOR"
    return "OK"


def aci_saude_montar(tops, cpus, mems, procs, chs, psus, fans, sensores, temps):
    L0 = _aci_limpo
    n_ = lambda dn: _rx1(r"node-([0-9]+)", dn)  # noqa: E731
    sistemas = {}
    for x in tops:
        node = L0(x.get("id"))
        if node == "NA":
            continue
        dev = L0(x.get("name"))
        m = re.search(r"-(SP2|SP3|SP4|SPA)-", dev)
        sistemas[node] = {"site": m.group(1) if m else "NA", "device": dev, "node": node, "role": L0(x.get("role")), "serial": L0(x.get("serial")),
                          "versao": L0(x.get("version")), "estado": L0(x.get("state")), "uptime": L0(x.get("systemUpTime"))}
    pct = lambda v: f"{min(100.0, max(0.0, v)):.2f}"  # noqa: E731
    cpu_sw, mem_sw, cpu_apic, mem_apic = {}, {}, {}, {}
    for x in cpus:
        node, idle = n_(x.get("dn")), _aci_num(x.get("idleAvg"))
        if node != "NA" and idle is not None:
            cpu_sw[node] = pct(100.0 - idle)
    for x in mems:
        node, v = n_(x.get("dn")), _aci_num(x.get("percUsedMemoryAvg"))
        if node != "NA" and v is not None:
            mem_sw[node] = pct(v)
    for x in procs:
        node = n_(x.get("dn"))
        if node == "NA":
            continue
        c = _aci_num(x.get("cpuPct"))
        if c is not None:
            cpu_apic[node] = pct(c)
        mx, fr = _aci_num(x.get("maxMemAlloc")), _aci_num(x.get("memFree"))
        if mx is not None and fr is not None and mx > 0:
            mem_apic[node] = pct((mx - fr) / mx * 100.0)
    chassi = {}
    for x in chs:
        node = n_(x.get("dn"))
        if node != "NA":
            chassi[node] = {"modelo": L0(x.get("model")), "oper": L0(x.get("operSt")), "serial": L0(x.get("ser"))}
    fontes = {}
    for x in psus:
        node, pid = n_(x.get("dn")), L0(x.get("id"))
        if node == "NA" or pid == "NA":
            continue
        op, fop = L0(x.get("operSt")), L0(x.get("fanOpSt"))
        fontes.setdefault(node, {})[pid] = {"oper": op, "fan": fop, "txt": f"fan:{fop}" if op == "ok" and fop not in ("NA", "ok") else op}
    ventoinhas = {}
    for x in fans:
        dn = str(x.get("dn") or "")
        node = n_(dn)
        if node == "NA":
            continue
        slot = int(_rx1(r"/ftslot-([0-9]+)/", dn, "999999"))
        ventoinhas.setdefault(node, []).append((slot, L0(x.get("id")), L0(x.get("operSt"))))
    papel = {k: v["role"] for k, v in sistemas.items()}
    defs = {}
    for x in sensores:
        dn = str(x.get("dn") or "")
        node, sid = n_(dn), _rx1(r"/sensor-([0-9]+)", dn)
        if node == "NA" or sid == "NA":
            continue
        ds, tp = L0(x.get("descr")), L0(x.get("type"))
        cat = None
        if re.search("controller", papel.get(node, ""), re.I):
            cat = {"dimm": "DIMM", "cpu": "CPU", "pch": "PCH"}.get(tp)
        elif tp == "inlet" or re.search("inlet", ds, re.I):
            cat = "Inlet"
        elif tp == "outlet" or re.search("outlet", ds, re.I):
            cat = "Outlet"
        elif re.search("vrm", ds, re.I):
            cat = "VRM"
        elif tp == "cpu" or re.search("processor|cpu", ds, re.I):
            cat = "CPU"
        elif tp == "asic":
            cat = "ASIC"
        if cat:
            defs[f"{node}|{sid}"] = {"node": node, "cat": cat, "sensor": ds, "minor": L0(x.get("minorThresh")), "major": L0(x.get("majorThresh")), "bruto": L0(x.get("value"))}
    atual = {}
    for x in temps:
        dn = str(x.get("dn") or "")
        node, sid, cur = n_(dn), _rx1(r"/sensor-([0-9]+)", dn), L0(x.get("currentLast"))
        if node != "NA" and sid != "NA" and cur != "NA":
            atual[f"{node}|{sid}"] = cur
    termico = {}
    for k, d in defs.items():
        cur = atual.get(k) or (d["bruto"] if d["bruto"] != "NA" else None)  # prioridade para eqptTemp15min
        if cur:
            termico.setdefault(d["node"], {}).setdefault(d["cat"], []).append({**d, "atual": cur})
    def exibir(lst):
        validos = [s for s in (lst or []) if _aci_num(s["atual"]) is not None]
        if not validos:
            return None
        s = max(validos, key=lambda s: _aci_num(s["atual"]))  # sempre o sensor mais quente da categoria
        mi, ma = _aci_num(s["minor"]), _aci_num(s["major"])
        return {"sensor": s["sensor"].replace(" ", "_"), "minor": _aci_fmt(mi) if mi and mi > 0 else "NA", "major": _aci_fmt(ma) if ma and ma > 0 else "NA",
                "atual": _aci_fmt(_aci_num(s["atual"])), "status": _aci_termico(s)}
    L = []
    for node, sy in sistemas.items():
        ctrl = bool(re.search("controller", sy["role"], re.I))
        ch = chassi.get(node, {})
        serial = sy["serial"] if sy["serial"] != "NA" or ch.get("serial", "NA") == "NA" else ch["serial"]
        fs = fontes.get(node, {})
        fv = sorted(ventoinhas.get(node, []), key=lambda f: (f[0], f[1]))
        tm = termico.get(node, {})
        problemas, critico = 0, False
        if sy["estado"] not in ("NA", "in-service"):
            problemas += 1
        if ch.get("oper", "NA") not in ("NA", "online"):
            problemas += 1
        problemas += sum(1 for p in fs.values() if p["oper"] not in ("NA", "ok") or p["fan"] not in ("NA", "ok"))
        problemas += sum(1 for f in fv if f[2] not in ("NA", "ok"))  # todas as fans contam, não só as 8 exibidas
        for lst in tm.values():
            for s in lst:
                st = _aci_termico(s)
                if st == "MAJOR":
                    problemas, critico = problemas + 1, True
                elif st == "MINOR":
                    problemas += 1
        status = "RED" if critico or problemas >= 2 else "GREEN" if problemas == 0 else "YELLOW"
        L.append({**sy, "serial": serial, "status": status, "problemas": problemas, "modelo": ch.get("modelo", "NA"), "chassis": ch.get("oper", "NA"),
                  "cpu": (cpu_apic if ctrl else cpu_sw).get(node, "NA"), "memoria": (mem_apic if ctrl else mem_sw).get(node, "NA"),
                  "psu": [fs[str(i)]["txt"] if str(i) in fs else "NA" for i in range(1, 5)], "fan": [fv[i][2] if i < len(fv) else "NA" for i in range(8)],
                  "temps": {campo: exibir(tm.get(cat)) for cat, campo in ACI_SAUDE_TEMPS}})
    L.sort(key=lambda x: int(x["node"]) if x["node"].isdigit() else 0)
    return L


def aci_saude_fabric(f, forcar=False):
    def q(f):
        r = aci_consultar(f, ACI_SAUDE_CLASSES, aci_saude_montar)
        r["devices"] = r.pop("itens")
        return r
    return aci_cache("saude", f, 60, forcar, q)


async def aci_saude_api(req):
    f = next((x for x in aci_fabrics() if x["id"] == req.query_params.get("id")), None)
    if not f:
        return erro("Fabric não encontrado.", 404)
    return j({"ok": True, "fabric": await run_in_threadpool(aci_saude_fabric, f, req.query_params.get("forcar") == "1"), "ttl": 60})


# ---------- ACI › Dashboard: resumo das cinco telas (usa os mesmos caches, nenhuma consulta nova ao APIC)
ACI_DASH_LIMITES = {"cpu_alerta": 80.0, "cpu_critico": 90.0, "mem_alerta": 80.0, "mem_critico": 90.0}
ACI_DASH_MAX_POR_TIPO = 10  # itens de Interfaces e Transceivers por fabric na lista de problemas; o resto vira uma linha de resumo
ACI_DASH_TEMP_NOME = {"inlet": "Inlet", "outlet": "Outlet", "cpu_temp": "CPU", "asic": "ASIC", "vrm": "VRM", "dimm": "DIMM", "pch": "PCH"}


def aci_dash_fabric(f, forcar=False):
    from concurrent.futures import ThreadPoolExecutor
    fontes = {"bgp": aci_bgp_fabric, "inv": aci_inv_fabric, "if": aci_if_fabric, "trx": aci_trx_fabric, "saude": aci_saude_fabric}
    with ThreadPoolExecutor(max_workers=5) as ex:
        fut = {k: ex.submit(fn, f, forcar) for k, fn in fontes.items()}
        R = {k: v.result() for k, v in fut.items()}
    num = lambda v: _aci_num(v) if v not in (None, "NA") else None  # noqa: E731
    probs, erros = [], {k: v["erro"] for k, v in R.items() if v.get("erro")}
    P = lambda sev, dev, origem, det, node="": probs.append({"sev": sev, "device": dev, "origem": origem, "detalhe": det, "node": node})  # noqa: E731
    # Inventário
    nodes = R["inv"].get("nodes") or []
    inativos = [n for n in nodes if n["role"] != "controller" and n["estado_fabric"] != "active"]
    for n in inativos:
        P("critico", n["node_nome"], "Inventário", f"Node {n['estado_fabric']} no fabric", n["node"])
    # BGP: sessões iBGP (multipod/IPN) não entram como problema, ficam só contadas
    peers = R["bgp"].get("peers") or []
    ebgp_down = [p for p in peers if not p["up"] and p["tipo"] != "ibgp"]
    for p in ebgp_down:
        extra = " · ".join(x for x in (p["descricao"] if p["descricao"] != "NA" else "", f"AS {p['asn']}" if p["asn"] != "NA" else "") if x)
        P("critico", p["node_nome"], "BGP", f"Peer {p['peer']} {p['status']}" + (f" · {extra}" if extra else ""), p["node"])
    # System Health
    devs = R["saude"].get("devices") or []
    temps = []
    for d in devs:
        for k, t in (d.get("temps") or {}).items():
            if not t:
                continue
            temps.append({"device": d["device"], "sensor": ACI_DASH_TEMP_NOME.get(k, k), "atual": num(t["atual"]), "major": num(t["major"]), "status": t["status"]})
            if t["status"] in ("MAJOR", "MINOR"):
                lim = t["major"] if t["status"] == "MAJOR" else t["minor"]
                P("critico" if t["status"] == "MAJOR" else "alerta", d["device"], "System Health",
                  f"{ACI_DASH_TEMP_NOME.get(k, k)} {t['sensor']} {t['atual']} °C ({t['status'].title()} {lim} °C)", d["node"])
        for i, v in enumerate(d["psu"], 1):
            if v not in ("NA", "ok"):
                P("alerta", d["device"], "System Health", f"PSU{i} {v}", d["node"])
        for i, v in enumerate(d["fan"], 1):
            if v not in ("NA", "ok"):
                P("alerta", d["device"], "System Health", f"FAN{i} {v}", d["node"])
        if d["estado"] not in ("NA", "in-service"):
            P("alerta", d["device"], "System Health", f"State {d['estado']}", d["node"])
        if d["chassis"] not in ("NA", "online"):
            P("alerta", d["device"], "System Health", f"Chassis {d['chassis']}", d["node"])
        for campo, rot, ka, kc in (("cpu", "CPU", "cpu_alerta", "cpu_critico"), ("memoria", "Memória", "mem_alerta", "mem_critico")):
            v = num(d[campo])
            if v is not None and v >= ACI_DASH_LIMITES[ka]:
                P("critico" if v >= ACI_DASH_LIMITES[kc] else "alerta", d["device"], "System Health", f"{rot} {d[campo]}%", d["node"])
    # Interfaces: CRC é crítico, RX/TX errors é alerta
    ifs = R["if"].get("ifs") or []
    com_erro = [x for x in ifs if (num(x["rx_err"]) or 0) > 0 or (num(x["tx_err"]) or 0) > 0 or (num(x["crc"]) or 0) > 0]
    com_erro.sort(key=lambda x: (-(num(x["crc"]) or 0), -((num(x["rx_err"]) or 0) + (num(x["tx_err"]) or 0))))
    for x in com_erro[:ACI_DASH_MAX_POR_TIPO]:
        crc = num(x["crc"]) or 0
        desc = f" {x['descricao']}" if x["descricao"] != "NA" else ""
        P("critico" if crc > 0 else "alerta", x["device"], "Interfaces", f"{x['interface']}{desc} · CRC {int(crc)} · RX Err {x['rx_err']} · TX Err {x['tx_err']}", x["node"])
    if len(com_erro) > ACI_DASH_MAX_POR_TIPO:
        P("alerta", "", "Interfaces", f"Mais {len(com_erro) - ACI_DASH_MAX_POR_TIPO} interfaces com erros em ACI › Interfaces")
    # Transceivers: inserido, porta admin up e oper down
    trx = R["trx"].get("trx") or []
    trx_down = [t for t in trx if t["admin"] == "up" and t["oper"] != "up"]
    for t in trx_down[:ACI_DASH_MAX_POR_TIPO]:
        P("critico", t["node_nome"], "Transceivers", f"{t['interface']} {t['pid']} oper {t['oper']}" + (f" · {t['descricao']}" if t["descricao"] not in ("NA", "") else ""), t["node"])
    if len(trx_down) > ACI_DASH_MAX_POR_TIPO:
        P("critico", "", "Transceivers", f"Mais {len(trx_down) - ACI_DASH_MAX_POR_TIPO} transceivers oper down em ACI › Transceivers")
    criticos, alertas = sum(p["sev"] == "critico" for p in probs), sum(p["sev"] == "alerta" for p in probs)
    status = "RED" if criticos or erros else "YELLOW" if alertas else "GREEN"
    pior = max((t for t in temps if t["atual"] is not None), key=lambda t: (t["status"] == "MAJOR", t["status"] == "MINOR", t["atual"] / t["major"] if t["major"] else 0), default=None)
    topo = lambda campo: sorted(({"device": d["device"], "v": num(d[campo])} for d in devs if num(d[campo]) is not None), key=lambda x: -x["v"])[:10]  # noqa: E731
    base = R["inv"] if R["inv"].get("apic") else next((v for v in R.values() if v.get("apic")), R["inv"])
    return {"id": f["id"], "nome": f["nome"], "apic": base.get("apic", ""), "duracao_ms": base.get("duracao_ms", 0), "quando": max((v.get("quando") or "") for v in R.values()),
            "erros": erros, "status": status, "criticos": criticos, "alertas": alertas, "problemas": probs,
            "bgp": {"total": len(peers), "up": sum(p["up"] for p in peers), "ebgp_down": len(ebgp_down), "ibgp_down": sum(1 for p in peers if not p["up"] and p["tipo"] == "ibgp")},
            "nodes": {"total": len(nodes), "inativos": len(inativos), "controllers": sum(n["role"] == "controller" for n in nodes), "spines": sum(n["role"] == "spine" for n in nodes),
                      "leafs": sum(n["role"] == "leaf" for n in nodes)},
            "saude": {k: sum(d["status"] == k for d in devs) for k in ("GREEN", "YELLOW", "RED")},
            "ifs": {"total": len(ifs), "up": sum(x["oper"] == "up" for x in ifs), "admin_down": sum(x["admin"] == "down" for x in ifs), "erros": len(com_erro),
                    "crc": sum(1 for x in ifs if (num(x["crc"]) or 0) > 0)},
            "trx": {"total": len(trx), "down": len(trx_down)},
            "temp_pior": pior, "top_cpu": topo("cpu"), "top_mem": topo("memoria"),
            "top_ifs": [{"device": x["device"], "interface": x["interface"], "descricao": x["descricao"], "crc": x["crc"], "rx_err": x["rx_err"]} for x in com_erro[:10]],
            "top_temp": sorted((t for t in temps if t["atual"] is not None), key=lambda t: -(t["atual"] / t["major"] if t["major"] else t["atual"] / 100))[:10],
            "versoes": [{"device": n["node_nome"], "role": n["role"], "versao": n["versao"]} for n in nodes if n["versao"] != "NA"],
            "limites": ACI_DASH_LIMITES}


async def aci_dash_api(req):
    f = next((x for x in aci_fabrics() if x["id"] == req.query_params.get("id")), None)
    if not f:
        return erro("Fabric não encontrado.", 404)
    return j({"ok": True, "fabric": await run_in_threadpool(aci_dash_fabric, f, req.query_params.get("forcar") == "1"), "ttl": 60})


# ---------- ACI › Switch: visão de um switch com o painel frontal (usa os caches de Inventário, System Health, Interfaces e Transceivers)
# Painel frontal por modelo (datasheets da Cisco): trechos (forma, primeira porta, última porta) do módulo 1.
# As portas do modelo que o APIC não devolver aparecem como "não configurada". Modelo fora da lista: deduz pelos transceivers.
ACI_MODELOS = {
    "N9K-C93180YC-FX": (("sfp", 1, 48), ("qsfp", 49, 54)),      # 48 x 1/10/25G SFP28 + 6 x 40/100G QSFP28
    "N9K-C93180YC-FX3": (("sfp", 1, 48), ("qsfp", 49, 54)),
    "N9K-C93180YC-EX": (("sfp", 1, 48), ("qsfp", 49, 54)),
    "N9K-C93240YC-FX2": (("sfp", 1, 48), ("qsfp", 49, 60)),     # 48 x SFP28 + 12 x QSFP28
    "N9K-C93360YC-FX2": (("sfp", 1, 96), ("qsfp", 97, 108)),    # 96 x SFP28 + 12 x QSFP28 (2RU)
    "N9K-C93108TC-FX": (("rj45", 1, 48), ("qsfp", 49, 54)),     # 48 x 100M/1/10GBASE-T + 6 x QSFP28
    "N9K-C93108TC-EX": (("rj45", 1, 48), ("qsfp", 49, 54)),
    "N9K-C93108TC-FX3P": (("rj45", 1, 48), ("qsfp", 49, 54)),
    "N9K-C93216TC-FX2": (("rj45", 1, 96), ("qsfp", 97, 108)),   # 96 x 10GBASE-T + 12 x QSFP28
    "N9K-C9348GC-FXP": (("rj45", 1, 48), ("sfp", 49, 52), ("qsfp", 53, 54)),  # 48 x 1GBASE-T + 4 x SFP28 + 2 x QSFP28
    "N9K-C9336C-FX2": (("qsfp", 1, 36),),                         # 36 x 40/100G QSFP28
    "N9K-C9364C": (("qsfp", 1, 64), ("sfp", 65, 66)),             # 64 x QSFP28 + 2 x 1/10G SFP+ (2RU)
    "N9K-C9364C-GX": (("qsfp", 1, 64),),
    "N9K-C9332C": (("qsfp", 1, 32), ("sfp", 33, 34)),             # 32 x QSFP28 + 2 x 1/10G SFP+
    "N9K-C9316D-GX": (("qsfp", 1, 16),),
}


def aci_trx_categoria(pid, tipo="", tipo_nome=""):
    """Tipo do transceiver pelo PID (e pelo typeName do APIC quando vier): eletrico, dac, fibra-mm, fibra-sm ou outro."""
    t = f"{pid} {tipo_nome}".upper()
    if re.search(r"GLC-T|SFP-10G-T|SFP-GE-T|BASE-T\b|-T$", t):
        return "eletrico"
    if re.search(r"-CU|CU\d+M|TWINAX|DAC", t):
        return "dac"
    if re.search(r"LRM|SR|SX|BIDI|-BD|CSR|SL\b|AOC|MMF", t):
        return "fibra-mm"
    if re.search(r"LR|ER|ZR|LX|EX|ZX|LH|CWDM|DWDM|SMF|FR\d?|DR\d?", t):
        return "fibra-sm"
    return "outro"


def _aci_num_porta(iface):
    m = re.match(r"eth(\d+)/(\d+)(?:/(\d+))?$", iface or "")
    return (int(m.group(1)), int(m.group(2)), int(m.group(3) or 0)) if m else (999, 999, 0)


def aci_switch_dados(f, node, forcar=False):
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(max_workers=4) as ex:
        fut = {k: ex.submit(fn, f, forcar) for k, fn in (("inv", aci_inv_fabric), ("saude", aci_saude_fabric), ("if", aci_if_fabric), ("trx", aci_trx_fabric))}
        R = {k: v.result() for k, v in fut.items()}
    inv = next((n for n in R["inv"].get("nodes") or [] if n["node"] == node), None)
    if not inv and R["inv"].get("erro"):
        return None, R["inv"]["erro"]
    if not inv:
        return None, "Node não encontrado nesse fabric."
    saude = next((d for d in R["saude"].get("devices") or [] if d["node"] == node), None)
    fcot = {t["interface"]: t for t in R["trx"].get("trx") or [] if t["node"] == node}
    ifs = sorted((x for x in R["if"].get("ifs") or [] if x["node"] == node), key=lambda x: _aci_num_porta(x["interface"]))
    modelo = (saude or {}).get("modelo") if (saude or {}).get("modelo", "NA") != "NA" else inv["modelo"]
    cat = ACI_MODELOS.get(modelo)
    portas = []
    for x in ifs:
        mod, num, sub = _aci_num_porta(x["interface"])
        t = fcot.get(x["interface"])
        portas.append({**x, "modulo": mod, "num": num, "sub": sub, "nao_config": False,
                       "fcot": {"pid": t["pid"], "serial": t["serial"], "tipo": t["tipo"], "tipo_nome": t.get("tipo_nome", "NA"),
                                "categoria": aci_trx_categoria(t["pid"], t["tipo"], t.get("tipo_nome", "")),
                                **{k: t.get(k) for k in ("rx", "tx", "temp", "rx_st", "tx_st", "temp_st", "rx_lanes", "tx_lanes", "temp_lanes", "dom") if k in t}} if t else None})
    if cat:  # modelo conhecido: forma pelo datasheet e as portas que faltam entram como não configuradas
        forma_de = {n: fm for fm, a, b in cat for n in range(a, b + 1)}
        tem = {p["num"] for p in portas if p["modulo"] == 1}
        vazio = {k: "NA" for k in ("device", "descricao", "mac", "admin", "oper", "modo", "vlan", "policy", "trx", "velocidade", "lldp", "cdp")}
        vazio.update({k: "0" for k in ("rx_err", "tx_err", "rx_desc", "tx_desc", "drop", "crc")})
        for n, fm in forma_de.items():
            if n not in tem:
                portas.append({**vazio, "node": node, "interface": f"eth1/{n}", "modulo": 1, "num": n, "sub": 0, "nao_config": True, "fcot": None})
        portas.sort(key=lambda p: (p["modulo"], p["num"], p["sub"]))
    for mod in sorted({p["modulo"] for p in portas}):
        pm = [p for p in portas if p["modulo"] == mod]
        if cat and mod == 1:
            for p in pm:
                p["forma"] = forma_de.get(p["num"], "qsfp" if p["fcot"] and str(p["fcot"]["tipo"]).lower().startswith("qsfp") else "sfp")
            continue
        # sem catálogo: a primeira QSFP inserida marca onde começam as portas largas
        larga = [p["num"] for p in pm if p["fcot"] and str(p["fcot"]["tipo"]).lower().startswith("qsfp")]
        estreita = [p["num"] for p in pm if p["fcot"] and not str(p["fcot"]["tipo"]).lower().startswith("qsfp")]
        n = min(larga) - 1 if larga and (not estreita or min(larga) > max(estreita)) else max((p["num"] for p in pm), default=0)
        for p in pm:
            p["forma"] = "sfp" if p["num"] <= n else "qsfp"
    return {"fabric": {"id": f["id"], "nome": f["nome"], "apic": R["inv"].get("apic", ""), "quando": max((v.get("quando") or "") for v in R.values())},
            "node": inv, "saude": saude, "modelo": modelo, "catalogo": bool(cat), "portas": portas,
            "erros": {k: v["erro"] for k, v in R.items() if v.get("erro")}}, ""


async def aci_switch_api(req):
    f = next((x for x in aci_fabrics() if x["id"] == req.query_params.get("id")), None)
    if not f:
        return erro("Fabric não encontrado.", 404)
    d, e = await run_in_threadpool(aci_switch_dados, f, str(req.query_params.get("node") or ""), req.query_params.get("forcar") == "1")
    if not d:
        return erro(e, 404)
    return j({"ok": True, **d, "ttl": 60})


def aci_portas_resumo(f, forcar=False):
    """Portas por switch: total (pelo modelo do catálogo, ou as que o APIC devolver), em uso (oper up) e disponíveis (o resto)."""
    inv, ifs = aci_inv_fabric(f, forcar), aci_if_fabric(f, forcar)
    fis = {}  # node -> {(módulo, porta): up?}; portas em breakout contam como uma porta física
    for x in ifs.get("ifs") or []:
        mod, num, _ = _aci_num_porta(x["interface"])
        if mod == 999:
            continue
        k = (mod, num)
        d = fis.setdefault(x["node"], {})
        d[k] = d.get(k, False) or x["oper"] == "up"
    R = {}
    for n in inv.get("nodes") or []:
        if n["role"] not in ("spine", "leaf"):
            continue
        portas = fis.get(n["node"], {})
        cat = ACI_MODELOS.get(n["modelo"])
        chaves = set(portas)
        if cat:
            chaves |= {(1, p) for _, a, b in cat for p in range(a, b + 1)}
        total, up = len(chaves), sum(1 for v in portas.values() if v)
        R[n["node"]] = {"total": total, "up": up, "livres": total - up, "pct": round(up * 100 / total, 1) if total else 0.0}
    return {"portas": R, "erro": ifs.get("erro") or inv.get("erro") or ""}


ACI_EXPORTAR_TELAS = {"inventario": "Inventário", "interfaces": "Interfaces", "transceivers": "Transceivers", "system-health": "System Health"}


def gerar_xlsx_aci(titulo, filtro, colunas, linhas, gerado_em, usuario):
    """Planilha da tela do ACI como está (busca, filtros de coluna e ordenação já aplicados no navegador)."""
    from openpyxl import Workbook
    from openpyxl.styles import Font, PatternFill
    from openpyxl.utils import get_column_letter
    F, AZUL = "Arial", "1F6FEB"
    wb = Workbook()
    ws = wb.active
    ws.title = titulo[:31]
    ws["A1"] = f"ACI · {titulo}"
    ws["A1"].font = Font(name=F, size=14, bold=True, color=AZUL)
    ws["A2"] = f"{len(linhas)} linhas · gerado em {gerado_em} por {usuario} (Phantom)" + (f" · filtros: {filtro}" if filtro else "")
    ws["A2"].font = Font(name=F, size=9, color="667085")
    cab, fonte = 4, Font(name=F, size=10)
    larg = [len(c) for c in colunas]
    for i, nome in enumerate(colunas, 1):
        c = ws.cell(row=cab, column=i, value=nome)
        c.font = Font(name=F, bold=True, color="FFFFFF", size=10)
        c.fill = PatternFill("solid", fgColor=AZUL)
    for k, lin in enumerate(linhas, cab + 1):
        for i, v in enumerate(lin, 1):
            if isinstance(v, bool) or v is None:
                v = "" if v is None else str(v)
            elif isinstance(v, str) and re.fullmatch(r"-?\d{1,12}", v.strip()) and not (len(v.strip()) > 1 and v.strip().startswith("0")):
                v = int(v.strip())  # node, pod, contagens: número de verdade para somar e ordenar no Excel
            elif isinstance(v, str) and re.fullmatch(r"-?(0|[1-9]\d{0,11})\.\d{1,6}", v.strip()):
                v = float(v.strip())  # CPU %, memória %, potência
            ws.cell(row=k, column=i, value=v).font = fonte
            larg[i - 1] = max(larg[i - 1], min(60, len(str(v))))
    for i, w in enumerate(larg, 1):
        ws.column_dimensions[get_column_letter(i)].width = max(8, w + 2)
    ws.freeze_panes = ws.cell(row=cab + 1, column=1)
    ws.auto_filter.ref = f"A{cab}:{get_column_letter(len(colunas))}{cab + max(1, len(linhas))}"
    buf = io.BytesIO()
    wb.save(buf)
    return buf.getvalue()


async def aci_exportar_api(req):
    try:
        d = await req.json()
        tela = str(d.get("tela") or "")
        if tela not in ACI_EXPORTAR_TELAS:
            raise ValueError("Tela inválida.")
        cols = d.get("colunas")
        lins = d.get("linhas")
        if not isinstance(cols, list) or not cols or len(cols) > 60 or not isinstance(lins, list) or len(lins) > 300000:
            raise ValueError("Dados inválidos para exportar.")
        cols = [str(c)[:80] for c in cols]
        lins = [[(x if isinstance(x, (int, float)) and not isinstance(x, bool) else str(x if x is not None else "")[:2000]) for x in (l[:len(cols)] if isinstance(l, list) else [])] for l in lins]
        filtro = str(d.get("filtro") or "")[:300]
    except ValueError as ex:
        return erro(str(ex))
    except Exception:
        return erro("Pedido inválido.")
    agora_dt = datetime.now(FUSO)
    titulo = ACI_EXPORTAR_TELAS[tela]
    dados = await run_in_threadpool(gerar_xlsx_aci, titulo, filtro, cols, lins, agora_dt.strftime("%d/%m/%Y %H:%M"), req.state.usuario["usuario"])
    nome = f"aci-{tela}-{agora_dt.strftime('%Y-%m-%d-%H%M')}.xlsx"
    auditar(req, "aci", f"exportou {titulo} (Excel)", titulo, {"linhas": len(lins)})
    return Response(dados, media_type="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet",
                    headers={"Content-Disposition": f'attachment; filename="{nome}"', "Cache-Control": "no-store"})


def aci_resumo_fabric(f):
    """Números do card ACI da Home, tirados do mesmo cache das telas (nada de consulta extra se alguém já abriu)."""
    o = {"id": f["id"], "nome": f["nome"], "erro": ""}
    try:
        bgp, inv, sau, ifs, trx = (aci_bgp_fabric(f), aci_inv_fabric(f), aci_saude_fabric(f), aci_if_fabric(f), aci_trx_fabric(f))
    except Exception as ex:
        o["erro"] = str(ex)[:200]
        return o
    o["erro"] = next((r["erro"] for r in (bgp, inv, sau, ifs, trx) if r.get("erro")), "")
    eb = [p for p in bgp.get("peers") or [] if str(p.get("tipo", "")).lower() != "ibgp"]
    o.update({"bgp_total": len(eb), "bgp_down": sum(1 for p in eb if not p.get("up"))})
    o["int_down"] = sum(1 for t in ifs.get("ifs") or [] if t.get("admin") == "up" and t.get("oper") != "up")
    devs = sau.get("devices") or []
    o["psu"] = sum(1 for d in devs for x in d.get("psu") or [] if x not in ("NA", "ok"))
    o["fan"] = sum(1 for d in devs for x in d.get("fan") or [] if x not in ("NA", "ok"))
    sw = [d for d in devs if not re.search("controller", str(d.get("role", "")), re.I)]
    o.update({"sw_total": len(sw), "sw_ok": sum(1 for d in sw if d.get("status") == "GREEN")})
    o["inativos"] = [n["node_nome"] for n in inv.get("nodes") or [] if n.get("role") != "controller" and n.get("estado_fabric") != "active"]
    ruins = [t for t in trx.get("trx") or [] if t.get("oper") == "up" and t.get("dom") in ("alarm", "warning")]
    o["opt"] = len(ruins)
    pior = min((t for t in ruins if t.get("rx") not in (None, "NA")), key=lambda t: float(t["rx"]), default=None)
    o["opt_pior"] = f"{pior['node_nome']} {pior['interface']} Rx {pior['rx'].replace('.', ',')} dBm" if pior else ""
    return o


async def aci_resumo_api(req):
    fabs = aci_fabrics()
    if not fabs or not all(aci_credenciais()):
        return j({"ok": True, "fabrics": [], "quando": agora()})
    from concurrent.futures import ThreadPoolExecutor

    def todos():
        with ThreadPoolExecutor(max_workers=min(8, len(fabs))) as ex:
            return list(ex.map(aci_resumo_fabric, fabs))
    return j({"ok": True, "fabrics": await run_in_threadpool(todos), "quando": agora()})


# ---------------------------------------------------------------- Equinix: relatórios de energia e temperatura (API Report Center da Equinix)
EQX_BASE = (os.environ.get("EQUINIX_BASE_URL") or "https://api.equinix.com").strip().rstrip("/")
EQX_PADRAO = [  # relatórios usados pelo Dashboard: o id liga ao tratamento (tabela) de cada um; o nome é o do agendamento no portal da Equinix
    {"id": "circuito", "rotulo": "Power Consumption (Circuit)", "nome": "api-tech-redes-report-power-consumption-circuit-yerterday"},
    {"id": "cabinet", "rotulo": "Power Consumption (Cabinet)", "nome": "api-tech-redes-report-power-consumption-cabinet-yerterday"},
    {"id": "cage", "rotulo": "Power Consumption (Cage)", "nome": "api-tech-redes-report-cage-yerterday"},
    {"id": "temp", "rotulo": "Environmental (Temperature)", "nome": "api-tech-redes-report-temperature-cage-yerterday"},
    {"id": "umid", "rotulo": "Environmental (Humidity)", "nome": "api-tech-redes-report-humidity-cage-yerterday"}]
EQX_FIXOS = {x["id"] for x in EQX_PADRAO}


def eqx_lista_cfg():
    """Relatórios configurados em Equinix › Configuração: os 4 do Dashboard (sempre presentes) e os adicionais, só armazenados."""
    try:
        L = json.loads(cfg().get("eqx_relatorios") or "[]")
    except ValueError:
        L = []
    por_id = {x.get("id"): x for x in L if isinstance(x, dict)}
    fixos = [dict(p, nome=str((por_id.get(p["id"]) or {}).get("nome") or p["nome"])) for p in EQX_PADRAO]
    extras = [{"id": x["id"], "rotulo": str(x.get("rotulo") or ""), "nome": str(x.get("nome") or "")} for x in L
              if isinstance(x, dict) and str(x.get("id") or "").startswith("x_") and x.get("nome")]
    return fixos + extras


def eqx_relatorios():
    return {x["id"]: (x["nome"],) for x in eqx_lista_cfg() if x["nome"]}


EQX_INTERVALO = 6 * 3600
EQX_RETENCAO_DIAS = 730
EQX_STATUS_FORA = {"IN_PROGRESS", "ERROR", "FAILED", "PENDING", "CANCELLED", "QUEUED", "DELAYED"}  # sem arquivo ainda: tenta de novo na próxima coleta
EQX_JANELA_DIAS = 30  # na lista de relatórios da Equinix: importa todo relatório SUCCESS desse período que ainda não foi gravado
_eqx_ok = False
_eqx_lock = threading.Lock()
_eqx_coleta_lock = threading.Lock()
_eqx_tok = {"t": None, "exp": 0.0}
_eqx_tok_lock = threading.Lock()


def _eqx_cred():
    lim = lambda k: (os.environ.get(k) or "").strip().strip('"').strip("'")
    return lim("EQUINIX_CLIENT_ID"), lim("EQUINIX_CLIENT_SECRET")


def eqx_url():
    """True quando as credenciais da Equinix estão no .env (o nome ficou do tempo do coletor)."""
    cid, sec = _eqx_cred()
    return bool(cid and sec)


def _eqx_token(forcar=False):
    with _eqx_tok_lock:
        if not forcar and _eqx_tok["t"] and time.time() < _eqx_tok["exp"]:
            return _eqx_tok["t"]
        cid, sec = _eqx_cred()
        corpo = json.dumps({"client_id": cid, "client_secret": sec, "grant_type": "client_credentials", "password_encoding": "none"}).encode()
        req = urllib.request.Request(f"{EQX_BASE}/oauth2/v1/token", data=corpo, method="POST",
                                     headers={"Content-Type": "application/json", "Accept": "application/json"})
        try:
            with saida_abrir(req, 30) as r:
                d = json.loads(r.read().decode("utf-8", "replace"))
        except urllib.error.HTTPError as ex:
            raise RuntimeError(f"Falha ao obter o token na Equinix (HTTP {ex.code}). Confira EQUINIX_CLIENT_ID e EQUINIX_CLIENT_SECRET.") from None
        tok = (d.get("access_token") or "").strip()
        if not tok:
            raise RuntimeError("A Equinix não retornou access_token.")
        try:
            dur = int(d.get("token_timeout") or d.get("expires_in") or 3600)
        except (TypeError, ValueError):
            dur = 3600
        _eqx_tok.update(t=tok, exp=time.time() + max(0, dur - 60))
        return tok


def _eqx_get(rota, params=None, timeout=60):
    """GET autenticado na API da Equinix; renova o token e tenta de novo uma vez em caso de 401."""
    url = EQX_BASE + rota + ("?" + urllib.parse.urlencode(params) if params else "")
    for tentativa in (0, 1):
        req = urllib.request.Request(url, headers={"Authorization": f"Bearer {_eqx_token(forcar=tentativa == 1)}", "Accept": "application/json"})
        try:
            with saida_abrir(req, timeout) as r:
                return r.read()
        except urllib.error.HTTPError as ex:
            if ex.code == 401 and tentativa == 0:
                continue
            try:
                det = ex.read().decode("utf-8", "replace")[:200]
            except Exception:
                det = ""
            raise RuntimeError(f"HTTP {ex.code} em {rota}" + (f": {det}" if det else "")) from None


def _eqx_csv_linhas(dados):
    for cod in ("utf-8-sig", "utf-8"):
        try:
            txt = dados.decode(cod)
            break
        except UnicodeDecodeError:
            txt = None
    if txt is None:
        txt = dados.decode("latin-1", "replace")
    return [{str(k).strip(): v for k, v in r.items() if k is not None} for r in csv.DictReader(io.StringIO(txt))]


def _eqx_listar():
    """Relatórios do Report Center no período, do mais novo para o mais antigo."""
    L, off, lim = [], 0, 50
    for _ in range(40):
        d = json.loads(_eqx_get("/v1/reportCenter/reports", {"duration": EQX_JANELA_DIAS, "limit": lim, "offset": off,
                                                              "sorts": "-GENERATED_DATE", "statuses": "IN_PROGRESS,SUCCESS,ERROR"}).decode("utf-8", "replace"))
        pag = d.get("data") or []
        L += pag
        off += len(pag)  # avança pelo que veio de fato: a Equinix pode devolver menos itens que o limit pedido
        if not pag or off >= int((d.get("page") or {}).get("total") or 0):
            break
    return L


def _eqx_tabelas(c):
    global _eqx_ok
    if _eqx_ok:
        return
    c.executescript("""
    CREATE TABLE IF NOT EXISTS eqx_cage(dia TEXT NOT NULL, ibx TEXT, cage TEXT NOT NULL, asset TEXT, serial TEXT, usable_kva REAL, pec_cap REAL, pri_kva REAL, red_kva REAL,
        avg_kva REAL, peak_kva REAL, peak30_kva REAL, peak30_pct REAL, kwh REAL, report_id TEXT, PRIMARY KEY(dia, cage));
    CREATE TABLE IF NOT EXISTS eqx_cabinet(dia TEXT NOT NULL, ibx TEXT, cage TEXT, cabinet TEXT NOT NULL, ref TEXT, usable_kva REAL, pri_kva REAL, red_kva REAL, avg_kva REAL,
        avg_pct REAL, peak_kva REAL, peak30_kva REAL, peak30_pct REAL, kwh REAL, report_id TEXT, PRIMARY KEY(dia, cabinet));
    CREATE TABLE IF NOT EXISTS eqx_circuito(dia TEXT NOT NULL, ibx TEXT, cage TEXT, cabinet TEXT, serial TEXT NOT NULL, painel TEXT, circuito TEXT, lado TEXT, descricao TEXT,
        sold_amp REAL, breaker_amp REAL, usable_kva REAL, breaker_kva REAL, draw_amp REAL, draw_kva REAL, draw_usable_pct REAL, draw_breaker_pct REAL, kwh REAL,
        report_id TEXT, PRIMARY KEY(dia, serial));
    CREATE TABLE IF NOT EXISTS eqx_temp(dia TEXT NOT NULL, ibx TEXT, zona TEXT NOT NULL, fuso TEXT, t_med REAL, t_min REAL, t_max REAL, u_med REAL, u_min REAL, u_max REAL,
        report_id TEXT, PRIMARY KEY(dia, zona));
    CREATE TABLE IF NOT EXISTS eqx_mapas(id INTEGER PRIMARY KEY, nome TEXT NOT NULL, ibx TEXT, cage TEXT, layout TEXT NOT NULL, atualizado TEXT, por TEXT);
    CREATE TABLE IF NOT EXISTS eqx_umid(dia TEXT NOT NULL, ibx TEXT, zona TEXT NOT NULL, fuso TEXT, u_med REAL, u_min REAL, u_max REAL, report_id TEXT, PRIMARY KEY(dia, zona));
    DROP VIEW IF EXISTS eqx_amb;
    CREATE VIEW eqx_amb AS  -- temperatura e umidade juntas: a umidade do relatório próprio tem prioridade sobre a que vem no de temperatura
        SELECT t.dia, COALESCE(t.ibx, h.ibx) AS ibx, t.zona, COALESCE(t.fuso, h.fuso) AS fuso, t.t_med, t.t_min, t.t_max,
               COALESCE(h.u_med, t.u_med) AS u_med, COALESCE(h.u_min, t.u_min) AS u_min, COALESCE(h.u_max, t.u_max) AS u_max
        FROM eqx_temp t LEFT JOIN eqx_umid h ON h.dia = t.dia AND h.zona = t.zona
        UNION ALL
        SELECT h.dia, h.ibx, h.zona, h.fuso, NULL, NULL, NULL, h.u_med, h.u_min, h.u_max
        FROM eqx_umid h WHERE NOT EXISTS (SELECT 1 FROM eqx_temp t WHERE t.dia = h.dia AND t.zona = h.zona);
    CREATE TABLE IF NOT EXISTS eqx_coletas(id INTEGER PRIMARY KEY, quando TEXT NOT NULL, relatorio TEXT, report_id TEXT, gerado TEXT, linhas INTEGER, erro TEXT);
    CREATE TABLE IF NOT EXISTS eqx_bruto(report_id TEXT PRIMARY KEY, relatorio TEXT NOT NULL, gerado TEXT, dia TEXT, linhas INTEGER, dados TEXT, quando TEXT);
    CREATE INDEX IF NOT EXISTS ix_eqx_bruto ON eqx_bruto(relatorio, dia);
    CREATE TABLE IF NOT EXISTS eqx_processados(report_id TEXT PRIMARY KEY, relatorio TEXT, gerado TEXT, linhas INTEGER, quando TEXT);
    CREATE INDEX IF NOT EXISTS ix_eqx_cab_dia ON eqx_cabinet(dia);
    CREATE INDEX IF NOT EXISTS ix_eqx_circ_dia ON eqx_circuito(dia);
    """)
    _eqx_ok = True


def _eqx_chave(k):
    return re.sub(r"[^a-z0-9%]", "", str(k or "").lower().lstrip("\ufeff"))


def _eqx_linha(r):
    """Chaves normalizadas (sem espaço, maiúscula ou pontuação) para tolerar pequenas mudanças de cabeçalho na Equinix."""
    return {_eqx_chave(k): (v.strip() if isinstance(v, str) else v) for k, v in (r or {}).items()}


def _eqx_num(v):
    try:
        if v in (None, "", "NA", "N/A", "-"):
            return None
        return float(str(v).replace(",", ""))
    except ValueError:
        return None


def _eqx_dia(v):
    for fmt in ("%d-%b-%y", "%d-%b-%Y", "%Y-%m-%d", "%m/%d/%Y", "%d/%m/%Y"):
        try:
            return datetime.strptime(str(v).strip(), fmt).strftime("%Y-%m-%d")
        except (ValueError, TypeError):
            pass
    return None


def _eqx_txt(v):
    v = (v or "").strip() if isinstance(v, str) else v
    return None if v in ("", "NA", None) else v


def eqx_gravar_bruto(rel, payload):
    """Relatório adicional (sem tela ainda): guarda as linhas como vieram, para uma tela futura usar o histórico."""
    rows, rid = payload.get("rows") or [], str(payload.get("reportId") or "")
    dias = sorted({d for d in (_eqx_dia(_eqx_linha(r).get("date")) for r in rows) if d})
    with _eqx_lock, closing(conectar()) as c, c:
        _eqx_tabelas(c)
        c.execute("INSERT OR REPLACE INTO eqx_bruto VALUES(?,?,?,?,?,?,?)", (rid, rel, str(payload.get("generatedDate") or ""), dias[-1] if dias else None, len(rows),
                                                                          json.dumps(rows, ensure_ascii=False), agora()))
        c.execute("INSERT INTO eqx_coletas(quando, relatorio, report_id, gerado, linhas, erro) VALUES(?,?,?,?,?,?)", (agora(), rel, rid, str(payload.get("generatedDate") or ""), len(rows), ""))
        c.execute("DELETE FROM eqx_bruto WHERE quando < ?", ((datetime.now(FUSO) - timedelta(days=EQX_RETENCAO_DIAS)).strftime("%Y-%m-%d"),))
    return len(rows)


def eqx_gravar(rel, payload):
    if rel not in EQX_FIXOS:
        return eqx_gravar_bruto(rel, payload)
    rows, rid = payload.get("rows") or [], str(payload.get("reportId") or "")
    L = []
    for r in rows:
        x = _eqx_linha(r)
        dia = _eqx_dia(x.get("date"))
        if not dia:
            continue
        n = _eqx_num
        if rel == "cage" and x.get("cage"):
            L.append((dia, x.get("ibx"), x["cage"], _eqx_txt(x.get("cageasset")), _eqx_txt(x.get("cageserial")), n(x.get("usablekva")), n(x.get("drawcappeccap")),
                      n(x.get("primarydrawkva")), n(x.get("redundantdrawkva")), n(x.get("averagedrawkva")), n(x.get("dailypeakdrawkva")), n(x.get("average30daypeakdrawkva")),
                      n(x.get("average30daypeakdrawkvatodrawpeccap%")), n(x.get("totalkwh")), rid))
        elif rel == "cabinet" and x.get("cabinet"):
            L.append((dia, x.get("ibx"), x.get("cage"), x["cabinet"], _eqx_txt(x.get("customercabinetrefno")), n(x.get("usablekvainstalled")), n(x.get("primarydrawkva")),
                      n(x.get("redundantdrawkva")), n(x.get("averagedrawkva")), n(x.get("averagedrawkvatousablekvainstalled%")), n(x.get("dailypeakdrawkva")),
                      n(x.get("average30daypeakdrawkva")), n(x.get("average30daypeakdrawkvatousablekvainstalled%")), n(x.get("totalkwh")), rid))
        elif rel == "circuito" and x.get("circuitserial"):
            L.append((dia, x.get("ibx"), x.get("cage"), x.get("cabinet"), x["circuitserial"], _eqx_txt(x.get("electricalpanel")), _eqx_txt(x.get("circuit")), x.get("prired"),
                      _eqx_txt(x.get("assetdescription")), n(x.get("soldamp")), n(x.get("breakeramp")), n(x.get("usablekva")), n(x.get("breakerkva")), n(x.get("drawamp")),
                      n(x.get("drawkva")), n(x.get("drawtousablekva%")), n(x.get("drawtobreakerkva%")), n(x.get("kwh")), rid))
        elif rel == "umid" and x.get("zone"):
            L.append((dia, x.get("ibx"), x["zone"], _eqx_txt(x.get("timezone")), n(x.get("humidity%mean")), n(x.get("humidity%min")), n(x.get("humidity%max")), rid))
        elif rel == "temp" and x.get("zone"):
            L.append((dia, x.get("ibx"), x["zone"], _eqx_txt(x.get("timezone")), n(x.get("temperaturefmean")), n(x.get("temperaturefmin")), n(x.get("temperaturefmax")),
                      n(x.get("humidity%mean")), n(x.get("humidity%min")), n(x.get("humidity%max")), rid))
    sql = {"cage": "INSERT OR REPLACE INTO eqx_cage VALUES(" + ",".join("?" * 15) + ")",
           "cabinet": "INSERT OR REPLACE INTO eqx_cabinet VALUES(" + ",".join("?" * 15) + ")",
           "circuito": "INSERT OR REPLACE INTO eqx_circuito VALUES(" + ",".join("?" * 19) + ")",
           "temp": "INSERT OR REPLACE INTO eqx_temp VALUES(" + ",".join("?" * 11) + ")",
           "umid": "INSERT OR REPLACE INTO eqx_umid VALUES(" + ",".join("?" * 8) + ")"}[rel]
    with _eqx_lock, closing(conectar()) as c, c:
        _eqx_tabelas(c)
        if L:
            c.executemany(sql, L)
        c.execute("INSERT INTO eqx_coletas(quando, relatorio, report_id, gerado, linhas, erro) VALUES(?,?,?,?,?,?)",
                  (agora(), rel, rid, str(payload.get("generatedDate") or ""), len(L), "" if L or not rows else "Nenhuma linha reconhecida (cabeçalho diferente do esperado)."))
        lim = (datetime.now(FUSO) - timedelta(days=EQX_RETENCAO_DIAS)).strftime("%Y-%m-%d")
        for t in ("eqx_cage", "eqx_cabinet", "eqx_circuito", "eqx_temp", "eqx_umid"):
            c.execute(f"DELETE FROM {t} WHERE dia < ?", (lim,))
        c.execute("DELETE FROM eqx_coletas WHERE id NOT IN (SELECT id FROM eqx_coletas ORDER BY id DESC LIMIT 500)")
    return len(L)


def eqx_coletar():
    """Lista os relatórios no Report Center da Equinix, baixa os CSVs SUCCESS ainda não gravados (no máximo EQX_JANELA_DIAS atrás) e grava no banco."""
    if not eqx_url():
        return {"ok": False, "erro": "Configure EQUINIX_CLIENT_ID e EQUINIX_CLIENT_SECRET no .env e reinicie o Phantom."}
    if not _eqx_coleta_lock.acquire(blocking=False):
        return {"ok": False, "erro": "Já existe uma coleta da Equinix em andamento."}
    try:
        REL = eqx_relatorios()
        ROT = {x["id"]: x["rotulo"] for x in eqx_lista_cfg()}
        R = {k: {"linhas": 0, "relatorios": 0} for k in REL}
        try:
            itens = _eqx_listar()
        except Exception as ex:
            msg = erro_saida(ex, "api.equinix.com") if not isinstance(ex, RuntimeError) else str(ex)
            with closing(conectar()) as c, c:
                _eqx_tabelas(c)
                c.execute("INSERT INTO eqx_coletas(quando, relatorio, linhas, erro) VALUES(?,?,0,?)", (agora(), "lista", msg))
            return {"ok": False, "erro": msg, "relatorios": {k: {"erro": msg} for k in REL}}
        with closing(conectar()) as c:
            _eqx_tabelas(c)
            feitos = {r[0] for r in c.execute("SELECT report_id FROM eqx_processados")}
        norm = lambda v: str(v or "").strip().casefold()
        for rel, nomes in REL.items():
            alvo = {norm(n) for n in nomes}
            deste = [i for i in itens if norm(i.get("customReportName")) in alvo and i.get("reportId")]
            # como o coletor: baixa qualquer relatório pronto, não só os marcados SUCCESS; ficam de fora os que ainda estão sendo gerados ou falharam
            cand = [i for i in deste if str(i.get("status") or "").upper() not in EQX_STATUS_FORA and str(i["reportId"]) not in feitos]
            if deste and not cand and not any(str(i["reportId"]) in feitos for i in deste):
                st = {}
                for i in deste:
                    st[str(i.get("status") or "sem status")] = st.get(str(i.get("status") or "sem status"), 0) + 1
                R[rel]["erro"] = (f"{len(deste)} relatório(s) de {ROT.get(rel, rel)} na Equinix, nenhum pronto para download (status: " + ", ".join(f"{k} {n}" for k, n in st.items()) + ")"
                                  + (". A Equinix ainda não gerou o arquivo; o Phantom tenta de novo na próxima coleta." if any(k.upper() == "DELAYED" for k in st) else ""))
                with closing(conectar()) as c, c:
                    c.execute("INSERT INTO eqx_coletas(quando, relatorio, linhas, erro) VALUES(?,?,0,?)", (agora(), rel, R[rel]["erro"]))
            cand.sort(key=lambda i: str(i.get("generatedDate") or ""))  # do mais antigo ao mais novo: o mais recente prevalece
            for i in cand:
                rid = str(i["reportId"])
                try:
                    linhas = _eqx_csv_linhas(_eqx_get(f"/v1/reportCenter/reports/{urllib.parse.quote(rid)}/file", timeout=180))
                    n = eqx_gravar(rel, {"rows": linhas, "reportId": rid, "generatedDate": i.get("generatedDate")})
                    R[rel]["linhas"] += n
                    R[rel]["relatorios"] += 1
                    if n or not linhas:
                        with closing(conectar()) as c, c:
                            c.execute("INSERT OR REPLACE INTO eqx_processados VALUES(?,?,?,?,?)", (rid, rel, str(i.get("generatedDate") or ""), n, agora()))
                except Exception as ex:
                    msg = str(ex)[:300] if isinstance(ex, RuntimeError) else erro_saida(ex, "api.equinix.com")
                    R[rel]["erro"] = msg
                    with closing(conectar()) as c, c:
                        c.execute("INSERT INTO eqx_coletas(quando, relatorio, report_id, gerado, linhas, erro) VALUES(?,?,?,?,0,?)",
                                  (agora(), rel, rid, str(i.get("generatedDate") or ""), f"{msg} (status {i.get('status') or '?'})"))
        nada = [rel for rel, nomes in REL.items() if not any(norm(i.get("customReportName")) in {norm(n) for n in nomes} for i in itens)]
        if nada:
            vistos = {}
            for i in itens:
                k = f'{i.get("reportName") or "?"} / {i.get("customReportName") or "?"}'
                vistos[k] = vistos.get(k, 0) + 1
            msg = (f"Nenhum relatório de {', '.join(ROT.get(r, r) for r in nada)} na Equinix nos últimos {EQX_JANELA_DIAS} dias. Relatórios encontrados: "
                   + "; ".join(f"{k} ({n})" for k, n in sorted(vistos.items()))[:900])
            for rel in nada:
                R[rel]["erro"] = "Relatório não encontrado na Equinix"
            with closing(conectar()) as c, c:
                c.execute("INSERT INTO eqx_coletas(quando, relatorio, linhas, erro) VALUES(?,?,0,?)", (agora(), "lista", msg))
        with closing(conectar()) as c, c:
            if not any("erro" in v for v in R.values()):
                c.execute("INSERT INTO eqx_coletas(quando, relatorio, linhas, erro) VALUES(?,?,?,?)", (agora(), "lista", sum(v["linhas"] for v in R.values()), ""))
            c.execute("DELETE FROM eqx_processados WHERE quando < ?", ((datetime.now(FUSO) - timedelta(days=EQX_RETENCAO_DIAS)).strftime("%Y-%m-%d"),))
        return {"ok": not any("erro" in v for v in R.values()), "relatorios": R}
    finally:
        _eqx_coleta_lock.release()


_eqx_agora = threading.Event()  # acorda o agendador quando a configuração muda


def eqx_conf_agenda(conf=None):
    """Agenda da coleta da Equinix no formato da agenda de domínios (reaproveita dom_agenda/dom_proxima/dom_agenda_txt)."""
    conf = conf or cfg()
    return {"dom_dias": conf.get("eqx_dias") or CFG_PADRAO["eqx_dias"], "dom_horas": conf.get("eqx_horas") or CFG_PADRAO["eqx_horas"]}


def eqx_agenda_txt(conf=None):
    conf = conf or cfg()
    if conf.get("eqx_ativo", "1") != "1":
        return "coleta automática desligada"
    if conf.get("eqx_modo") == "agenda":
        return "coleta automática " + dom_agenda_txt(eqx_conf_agenda(conf))
    return f"coleta automática a cada {int(conf.get('eqx_intervalo_h') or 6)} h"


def trabalhador_equinix():
    time.sleep(90)
    while True:
        intervalo = EQX_INTERVALO
        try:
            conf = cfg()
            if conf.get("eqx_modo") == "agenda":  # agenda: espera o próximo dia e horário escolhidos
                prox = dom_proxima(eqx_conf_agenda(conf))
                espera = (prox - agora_sp()).total_seconds() if prox else 3600
                if _eqx_agora.wait(max(1, min(espera, 3600))):
                    _eqx_agora.clear()
                    continue  # configuração mudou: recalcula
                if not prox or agora_sp() < prox:
                    continue
                intervalo = 0
            else:
                intervalo = max(1, min(168, int(conf.get("eqx_intervalo_h") or 6))) * 3600
            if conf.get("eqx_ativo", "1") != "1":
                batida("equinix", "coleta automática desligada")
            elif not eqx_url():
                batida("equinix", "sem EQUINIX_CLIENT_ID / EQUINIX_CLIENT_SECRET")
            else:
                r = eqx_coletar()
                batida("equinix", r.get("erro") or " · ".join(f"{k} {v.get('relatorios', 0)} novo(s)" + (" com falha" if v.get("erro") else "") for k, v in r.get("relatorios", {}).items()))
        except Exception as ex:  # noqa: BLE001
            batida("equinix", f"erro: {str(ex)[:150]}")
        if intervalo:
            if _eqx_agora.wait(intervalo):
                _eqx_agora.clear()
        else:
            time.sleep(61)  # não repete a mesma execução da agenda no mesmo minuto


def _f2c(f):
    return None if f is None else round((f - 32) * 5 / 9, 2)


def eqx_dashboard(ibx, dias, j_ini=None, j_fim=None):
    with closing(conectar()) as c:
        _eqx_tabelas(c)
        filt, a = ("AND ibx=?", [ibx]) if ibx else ("", [])
        ibxs = eqx_ibxs(c, "eqx_cage", "eqx_cabinet", "eqx_circuito", "eqx_amb")
        ult = lambda t: c.execute(f"SELECT MAX(dia) FROM {t} WHERE 1=1 {filt}", a).fetchone()[0]  # noqa: E731
        d_cage, d_cab, d_circ, d_temp = ult("eqx_cage"), ult("eqx_cabinet"), ult("eqx_circuito"), ult("eqx_amb")
        ref = max([x for x in (d_cage, d_cab, d_circ, d_temp) if x] or [datetime.now(FUSO).strftime("%Y-%m-%d")])
        ini, fim = _eqx_janela(ref, dias, j_ini, j_fim)
        dmin = _eqx_minimo(c, ("eqx_cage", "eqx_amb"), filt, a)
        cages = [dict(r) for r in c.execute(f"SELECT * FROM eqx_cage WHERE dia=? {filt} ORDER BY peak30_pct DESC", [d_cage, *a])] if d_cage else []
        serie_kwh = [dict(r) for r in c.execute(f"SELECT dia, ibx, SUM(kwh) kwh FROM eqx_cage WHERE dia>=? AND dia<=? {filt} AND {EQX_ATU_CAGE} GROUP BY dia, ibx ORDER BY dia", [ini, fim, *a])]
        media30 = c.execute(f"SELECT AVG(t) FROM (SELECT SUM(kwh) t FROM eqx_cage WHERE dia>=? AND dia<? {filt} AND {EQX_ATU_CAGE} GROUP BY dia)",
                            [(datetime.strptime(ref, "%Y-%m-%d") - timedelta(days=30)).strftime("%Y-%m-%d"), d_cage or ref, *a]).fetchone()[0]
        temp_hoje = [dict(r) for r in c.execute(f"SELECT * FROM eqx_amb WHERE dia=? {filt} ORDER BY ibx, zona", [d_temp, *a])] if d_temp else []
        serie_temp = [dict(r) for r in c.execute(f"SELECT dia, ibx, zona, t_med, t_min, t_max, u_med FROM eqx_amb WHERE dia>=? AND dia<=? {filt} AND {EQX_ATU_ZONA} ORDER BY dia", [ini, fim, *a])]
        cabs = [dict(r) for r in c.execute(f"SELECT * FROM eqx_cabinet WHERE dia=? {filt} AND peak30_pct IS NOT NULL ORDER BY peak30_pct DESC LIMIT 8", [d_cab, *a])] if d_cab else []
        circ = [dict(r) for r in c.execute(f"SELECT * FROM eqx_circuito WHERE dia=? {filt}", [d_circ, *a])] if d_circ else []
        col = [dict(r) for r in c.execute("SELECT * FROM eqx_coletas ORDER BY id DESC LIMIT 8")]
    for t in temp_hoje:
        t.update(t_med_c=_f2c(t["t_med"]), t_min_c=_f2c(t["t_min"]), t_max_c=_f2c(t["t_max"]))
    for t in serie_temp:
        t.update(t_med_c=_f2c(t["t_med"]), t_min_c=_f2c(t["t_min"]), t_max_c=_f2c(t["t_max"]))
    # risco de redundância: se um lado cair, o outro carrega a soma; compara com a capacidade do lado menor
    G = {}
    for x in circ:
        if not x.get("cabinet"):
            continue
        g = G.setdefault(x["cabinet"], {"cabinet": x["cabinet"], "ibx": x["ibx"], "cage": x["cage"], "pri": 0.0, "red": 0.0, "cap_pri": 0.0, "cap_red": 0.0})
        lado = "red" if str(x.get("lado") or "").lower().startswith("red") else "pri"
        g[lado] += x.get("draw_kva") or 0
        g["cap_" + lado] += x.get("usable_kva") or 0
    risco = []
    for g in G.values():
        if g["cap_pri"] and g["cap_red"] and (g["pri"] + g["red"]) > 0:
            cap = min(g["cap_pri"], g["cap_red"])
            g.update(soma=round(g["pri"] + g["red"], 3), cap=round(cap, 3), pct=round((g["pri"] + g["red"]) * 100 / cap, 1), pri=round(g["pri"], 3), red=round(g["red"], 3))
            if g["pct"] >= 80:
                risco.append(g)
    risco.sort(key=lambda g: -g["pct"])
    k = {"kwh": sum(x["kwh"] or 0 for x in cages), "kwh_media30": media30, "avg_kva": sum(x["avg_kva"] or 0 for x in cages), "pec": sum(x["pec_cap"] or 0 for x in cages),
         "max_pct": max(cages, key=lambda x: x["peak30_pct"] or 0) if cages else None,
         "t_med": round(sum(t["t_med_c"] for t in temp_hoje if t["t_med_c"] is not None) / max(1, sum(1 for t in temp_hoje if t["t_med_c"] is not None)), 2) if temp_hoje else None,
         "t_max": max(temp_hoje, key=lambda t: t["t_max_c"] or -99) if temp_hoje else None,
         "u_med": round(sum(t["u_med"] for t in temp_hoje if t["u_med"] is not None) / max(1, sum(1 for t in temp_hoje if t["u_med"] is not None)), 1) if temp_hoje else None,
         "u_fora": sum(1 for t in temp_hoje if t["u_med"] is not None and not 40 <= t["u_med"] <= 60), "risco": len(risco)}
    return {"ok": True, "url": bool(eqx_url()), "ibxs": ibxs, "dias": {"cage": d_cage, "cabinet": d_cab, "circuito": d_circ, "temp": d_temp, "ref": ref, "ini": ini, "fim": fim, "min": dmin},
            "kpi": k, "cages": cages, "serie_kwh": serie_kwh, "temp": temp_hoje, "serie_temp": serie_temp, "cabinets": cabs, "risco": risco[:8], "coletas": col,
            "proxima": None, "agenda": eqx_agenda_txt()}


EQX_ATU_CAGE = "cage IN (SELECT cage FROM eqx_cage WHERE dia=(SELECT MAX(dia) FROM eqx_cage))"  # só o que veio no último relatório
EQX_ATU_ZONA = "zona IN (SELECT zona FROM eqx_amb WHERE dia=(SELECT MAX(dia) FROM eqx_amb))"


def eqx_ibxs(c, *tabelas):
    """IBX (data centers) presentes no último relatório de cada tipo: um site retirado dos relatórios some da tela sozinho."""
    return sorted({r[0] for t in tabelas for r in c.execute(f"SELECT DISTINCT ibx FROM {t} WHERE ibx IS NOT NULL AND dia=(SELECT MAX(dia) FROM {t})")})


def _eqx_janela(ref, dias, ini=None, fim=None):
    """Janela dos gráficos: os últimos `dias` até o relatório mais recente, ou o período escolhido (ini, fim) ao navegar nos gráficos."""
    fim = min(fim, ref) if fim else ref
    ini = ini if ini and ini <= fim else (datetime.strptime(fim, "%Y-%m-%d") - timedelta(days=dias - 1)).strftime("%Y-%m-%d")
    return ini, fim


def _eqx_minimo(c, tabelas, filt, a):
    return min([x for x in (c.execute(f"SELECT MIN(dia) FROM {t} WHERE 1=1 {filt}", a).fetchone()[0] for t in tabelas) if x] or [None])


def _eqx_periodo(c, tabelas, filt, a, dias, ini=None, fim=None):
    ref = max([x for x in (c.execute(f"SELECT MAX(dia) FROM {t} WHERE 1=1 {filt}", a).fetchone()[0] for t in tabelas) if x] or [datetime.now(FUSO).strftime("%Y-%m-%d")])
    return (ref, *_eqx_janela(ref, dias, ini, fim), _eqx_minimo(c, tabelas, filt, a))


def eqx_energia(ibx, dias, j_ini=None, j_fim=None):
    """Equinix › Energia: cages, cabinets e circuitos do último relatório de cada tipo, mais a série do período."""
    with closing(conectar()) as c:
        _eqx_tabelas(c)
        filt, a = ("AND ibx=?", [ibx]) if ibx else ("", [])
        ibxs = eqx_ibxs(c, "eqx_cage", "eqx_cabinet", "eqx_circuito")
        ref, ini, fim, dmin = _eqx_periodo(c, ("eqx_cage", "eqx_cabinet", "eqx_circuito"), filt, a, dias, j_ini, j_fim)
        ult = lambda t: c.execute(f"SELECT MAX(dia) FROM {t} WHERE 1=1 {filt}", a).fetchone()[0]  # noqa: E731
        d_cage, d_cab, d_circ = ult("eqx_cage"), ult("eqx_cabinet"), ult("eqx_circuito")
        cages = [dict(r) for r in c.execute(f"SELECT * FROM eqx_cage WHERE dia=? {filt} ORDER BY peak30_pct DESC", [d_cage, *a])] if d_cage else []
        serie_cage = [dict(r) for r in c.execute(f"SELECT dia, cage, ibx, avg_kva, peak_kva, pri_kva, red_kva, peak30_pct, kwh FROM eqx_cage WHERE dia>=? AND dia<=? {filt} AND {EQX_ATU_CAGE} ORDER BY dia", [ini, fim, *a])]
        cabs = [dict(r) for r in c.execute(f"SELECT * FROM eqx_cabinet WHERE dia=? {filt} ORDER BY cage, cabinet", [d_cab, *a])] if d_cab else []
        circ = [dict(r) for r in c.execute(f"SELECT * FROM eqx_circuito WHERE dia=? {filt}", [d_circ, *a])] if d_circ else []
        def serie(sql):  # {chave: [valor por dia do período]}, alinhado com a lista de dias devolvida
            dl = [r[0] for r in c.execute(f"SELECT DISTINCT dia FROM ({sql}) ORDER BY dia", [ini, fim, *a])]
            ix, S = {d: i for i, d in enumerate(dl)}, {}
            for k_, d_, v_ in c.execute(sql, [ini, fim, *a]):
                S.setdefault(k_, [None] * len(dl))[ix[d_]] = None if v_ is None else round(v_, 1)
            return dl, S
        dl_circ, serie_circ = serie(f"SELECT serial, dia, draw_usable_pct FROM eqx_circuito WHERE dia>=? AND dia<=? {filt}")
        dl_cab, serie_cab = serie(f"SELECT cabinet, dia, peak30_pct FROM eqx_cabinet WHERE dia>=? AND dia<=? {filt}")
        ant = {}  # circuito no relatório anterior: variação do uso
        d_ant = c.execute(f"SELECT MAX(dia) FROM eqx_circuito WHERE dia<? {filt}", [d_circ or "0", *a]).fetchone()[0]
        if d_ant:
            ant = {r[0]: r[1] for r in c.execute(f"SELECT serial, draw_usable_pct FROM eqx_circuito WHERE dia=? {filt}", [d_ant, *a])}
    for x in circ:
        x["serie"] = serie_circ.get(x["serial"], [])
        x["ant"] = ant.get(x["serial"])
    for x in cabs:
        x["serie"] = serie_cab.get(x["cabinet"], [])
    G = {}  # risco de redundância por cabinet: se um lado cair, o outro carrega a soma
    for x in circ:
        if not x.get("cabinet"):
            continue
        g = G.setdefault(x["cabinet"], {"cabinet": x["cabinet"], "ibx": x["ibx"], "cage": x["cage"], "pri": 0.0, "red": 0.0, "cap_pri": 0.0, "cap_red": 0.0, "n": 0})
        lado = "red" if str(x.get("lado") or "").lower().startswith("red") else "pri"
        g[lado] += x.get("draw_kva") or 0
        g["cap_" + lado] += x.get("usable_kva") or 0
        g["n"] += 1
    redund = []
    for g in G.values():
        if g["cap_pri"] and g["cap_red"] and (g["pri"] + g["red"]) > 0:
            cap = min(g["cap_pri"], g["cap_red"])
            g.update(soma=round(g["pri"] + g["red"], 3), cap=round(cap, 3), pct=round((g["pri"] + g["red"]) * 100 / cap, 1), pri=round(g["pri"], 3), red=round(g["red"], 3))
            redund.append(g)
    redund.sort(key=lambda g: -g["pct"])
    dias_cage = sorted({x["dia"] for x in serie_cage})
    tot_dia = {d: sum(x["kwh"] or 0 for x in serie_cage if x["dia"] == d) for d in dias_cage}
    k = {"kwh": sum(x["kwh"] or 0 for x in cages), "kwh_media": (sum(tot_dia.values()) / len(tot_dia)) if tot_dia else None,
         "kwh_periodo": sum(tot_dia.values()), "avg_kva": sum(x["avg_kva"] or 0 for x in cages), "peak_kva": sum(x["peak_kva"] or 0 for x in cages),
         "pec": sum(x["pec_cap"] or 0 for x in cages), "usable": sum(x["usable_kva"] or 0 for x in cages),
         "pri": sum(x["pri_kva"] or 0 for x in cages), "red": sum(x["red_kva"] or 0 for x in cages),
         "max_cage": max(cages, key=lambda x: x["peak30_pct"] or 0) if cages else None,
         "circ_total": len(circ), "circ_80": sum(1 for x in circ if (x.get("draw_usable_pct") or 0) >= 80),
         "circ_60": sum(1 for x in circ if 60 <= (x.get("draw_usable_pct") or 0) < 80),
         "cab_total": len(cabs), "cab_80": sum(1 for x in cabs if (x.get("peak30_pct") or 0) >= 80),
         "risco": sum(1 for g in redund if g["pct"] >= 80)}
    return {"ok": True, "url": bool(eqx_url()), "ibxs": ibxs, "dias": {"cage": d_cage, "cabinet": d_cab, "circuito": d_circ, "ref": ref, "ini": ini, "fim": fim, "min": dmin, "n": len(dias_cage)},
            "kpi": k, "cages": cages, "serie_cage": serie_cage, "cabinets": cabs, "circuitos": circ, "redundancia": redund, "agenda": eqx_agenda_txt(),
            "dias_circ": dl_circ, "dias_cab": dl_cab}


EQX_T_FAIXA = (18.0, 27.0)  # ASHRAE, faixa recomendada de temperatura (°C)
EQX_U_FAIXA = (8.0, 80.0)  # ASHRAE classe A1, umidade relativa permitida (%)
EQX_U_REC = 60.0  # ASHRAE, umidade relativa máxima recomendada (%)
EQX_ORV_FAIXA = (-9.0, 15.0)  # ASHRAE, ponto de orvalho recomendado (°C)
EQX_ORV_MAX = 17.0  # ASHRAE classe A1, ponto de orvalho máximo permitido (°C)


def eqx_orvalho(t, u):
    """Ponto de orvalho (°C) pela fórmula de Magnus, a partir da temperatura (°C) e da umidade relativa (%)."""
    if t is None or u is None or u <= 0:
        return None
    g = math.log(u / 100) + 17.62 * t / (243.12 + t)
    return round(243.12 * g / (17.62 - g), 2)


def eqx_temperatura(ibx, dias, j_ini=None, j_fim=None):
    """Equinix › Temperatura: zonas do último relatório (temperatura e umidade) e série diária do período, em °C, com análise do ambiente."""
    with closing(conectar()) as c:
        _eqx_tabelas(c)
        filt, a = ("AND ibx=?", [ibx]) if ibx else ("", [])
        ibxs = eqx_ibxs(c, "eqx_amb")
        ref, ini, fim, dmin = _eqx_periodo(c, ("eqx_amb",), filt, a, dias, j_ini, j_fim)
        d_temp = c.execute(f"SELECT MAX(dia) FROM eqx_amb WHERE 1=1 {filt}", a).fetchone()[0]
        hoje = [dict(r) for r in c.execute(f"SELECT * FROM eqx_amb WHERE dia=? {filt} ORDER BY ibx, zona", [d_temp, *a])] if d_temp else []
        serie = [dict(r) for r in c.execute(f"SELECT dia, ibx, zona, t_med, t_min, t_max, u_med, u_min, u_max FROM eqx_amb WHERE dia>=? AND dia<=? {filt} AND {EQX_ATU_ZONA} ORDER BY dia, ibx, zona", [ini, fim, *a])]
    for x in hoje + serie:
        x.update(t_med=_f2c(x["t_med"]), t_min=_f2c(x["t_min"]), t_max=_f2c(x["t_max"]))
        x["orvalho"] = eqx_orvalho(x["t_med"], x["u_med"])
    por = {}
    for x in serie:
        por.setdefault(x["zona"], []).append(x)
    lo, hi = EQX_T_FAIXA
    ulo, uhi = EQX_U_FAIXA
    olo, ohi = EQX_ORV_FAIXA
    med = lambda L: round(sum(L) / len(L), 2) if L else None  # noqa: E731
    vals = lambda S, k: [x[k] for x in S if x[k] is not None]  # noqa: E731

    def semana(S, k):  # média dos últimos 7 dias contra os 7 anteriores
        v = vals(S, k)
        return round(med(v[-7:]) - med(v[-14:-7]), 2) if len(v) >= 10 else None
    for z in hoje:
        S = por.get(z["zona"], [])
        amp = [x["t_max"] - x["t_min"] for x in S if x["t_max"] is not None and x["t_min"] is not None]
        z.update(p_max=max(vals(S, "t_max"), default=None), p_min=min(vals(S, "t_min"), default=None), p_med=med(vals(S, "t_med")),
                 pu_max=max(vals(S, "u_max"), default=None), pu_min=min(vals(S, "u_min"), default=None), pu_med=med(vals(S, "u_med")),
                 po_max=max(vals(S, "orvalho"), default=None), amp=med(amp), d7_t=semana(S, "t_med"), d7_u=semana(S, "u_med"),
                 dias_fora=sum(1 for x in S if (x["t_max"] is not None and x["t_max"] > hi) or (x["t_min"] is not None and x["t_min"] < lo)),
                 dias_u_rec=sum(1 for x in S if x["u_med"] is not None and x["u_med"] > EQX_U_REC),
                 t_ok=None if z["t_med"] is None else lo <= z["t_med"] <= hi and (z["t_max"] or z["t_med"]) <= hi and (z["t_min"] or z["t_med"]) >= lo,
                 u_ok=None if z["u_med"] is None else ulo <= z["u_med"] <= uhi and (z["orvalho"] is None or z["orvalho"] <= EQX_ORV_MAX),
                 u_rec=None if z["u_med"] is None else z["u_med"] <= EQX_U_REC and (z["orvalho"] is None or olo <= z["orvalho"] <= ohi))
    nome = lambda z: z["zona"]  # noqa: E731
    lista = lambda L: ", ".join(nome(z) for z in L[:4]) + (f" e mais {len(L) - 4}" if len(L) > 4 else "")  # noqa: E731
    br = lambda v: f"{v:.1f}".replace(".", ",")  # noqa: E731
    ins = []  # análise do ambiente, em frases curtas
    comT = [z for z in hoje if z["t_med"] is not None]
    comU = [z for z in hoje if z["u_med"] is not None]
    foraT = [z for z in comT if z["t_ok"] is False]
    if comT:
        ins.append({"nivel": "fa", "titulo": "Temperatura fora da faixa recomendada", "texto": f"{lista(foraT)} fora de {lo:g} a {hi:g} °C no último relatório."} if foraT else
                   {"nivel": "ok", "titulo": "Temperatura dentro da faixa recomendada", "texto": f"As {len(comT)} zonas ficaram entre {lo:g} e {hi:g} °C no último relatório."})
    foraU = [z for z in comU if z["u_ok"] is False]
    acimaR = [z for z in comU if z["u_ok"] is not False and z["u_med"] > EQX_U_REC]
    if foraU:
        mot = lambda z: f"umidade {br(z['u_med'])}%" if not ulo <= z["u_med"] <= uhi else f"ponto de orvalho {br(z['orvalho'])} °C"  # noqa: E731
        ins.append({"nivel": "fa", "titulo": "Umidade fora do permitido pela ASHRAE",
                    "texto": "; ".join(f"{nome(z)}: {mot(z)}" for z in foraU[:4]) + f". O permitido é de {ulo:g} a {uhi:g}% com ponto de orvalho até {EQX_ORV_MAX:g} °C."})
    if acimaR:
        ins.append({"nivel": "al", "titulo": f"Umidade acima da recomendada ({EQX_U_REC:g}%)", "texto": f"{lista(sorted(acimaR, key=lambda z: -z['u_med']))}. Ainda dentro do permitido (até {uhi:g}%)."})
    elif comU and not foraU:
        ins.append({"nivel": "ok", "titulo": "Umidade dentro da faixa recomendada", "texto": f"As {len(comU)} zonas ficaram até {EQX_U_REC:g}% de umidade relativa."})
    comO = [z for z in hoje if z["orvalho"] is not None]
    if comO:
        zo = max(comO, key=lambda z: z["orvalho"])
        ins.append({"nivel": "fa" if zo["orvalho"] > EQX_ORV_MAX else "al" if zo["orvalho"] > ohi else "ok", "titulo": f"Ponto de orvalho máximo: {br(zo['orvalho'])} °C",
                    "texto": f"{nome(zo)}. " + (f"Acima do limite permitido ({EQX_ORV_MAX:g} °C): aumenta o risco de condensação em superfícies frias." if zo["orvalho"] > EQX_ORV_MAX else
                                                 f"Acima do recomendado ({ohi:g} °C), mas dentro do permitido ({EQX_ORV_MAX:g} °C)." if zo["orvalho"] > ohi else
                                                 f"Dentro do recomendado ({olo:g} a {ohi:g} °C): sem risco de condensação.")})
    tend = [z for z in hoje if z["d7_t"] is not None]
    if tend:
        zt = max(tend, key=lambda z: abs(z["d7_t"]))
        if abs(zt["d7_t"]) >= 0.3:
            ins.append({"nivel": "al" if zt["d7_t"] >= 1 else "info", "titulo": f"{'Aquecimento' if zt['d7_t'] > 0 else 'Resfriamento'} na última semana",
                        "texto": f"{nome(zt)} {'subiu' if zt['d7_t'] > 0 else 'caiu'} {br(abs(zt['d7_t']))} °C na média dos últimos 7 dias contra os 7 anteriores."})
        else:
            ins.append({"nivel": "ok", "titulo": "Temperatura estável na última semana", "texto": "Nenhuma zona variou mais de 0,3 °C na média dos últimos 7 dias contra os 7 anteriores."})
    tu = [z for z in hoje if z["d7_u"] is not None and abs(z["d7_u"]) >= 3]
    if tu:
        zu = max(tu, key=lambda z: abs(z["d7_u"]))
        ins.append({"nivel": "info", "titulo": f"Umidade {'em alta' if zu['d7_u'] > 0 else 'em queda'} na última semana",
                    "texto": f"{nome(zu)} {'subiu' if zu['d7_u'] > 0 else 'caiu'} {br(abs(zu['d7_u']))} pontos percentuais contra a semana anterior."})
    am = [z for z in hoje if z["amp"] is not None]
    if am:
        za = max(am, key=lambda z: z["amp"])
        ins.append({"nivel": "al" if za["amp"] >= 2 else "info", "titulo": "Maior oscilação diária", "texto": f"{nome(za)} varia em média {br(za['amp'])} °C entre a mínima e a máxima do dia."})
    porIbx = {}
    for z in comT:
        porIbx.setdefault(z["ibx"], []).append(z["t_med"])
    if len(porIbx) > 1:
        mi = {k: sum(v) / len(v) for k, v in porIbx.items()}
        q, f = max(mi, key=mi.get), min(mi, key=mi.get)
        ins.append({"nivel": "info", "titulo": "Comparação entre IBX", "texto": f"{q} está {br(mi[q] - mi[f])} °C mais quente que {f} na média das zonas."})
    dfora = [z for z in hoje if z["dias_fora"]]
    if dfora:
        ins.append({"nivel": "al", "titulo": "Dias fora da faixa no período", "texto": "; ".join(f"{nome(z)}: {z['dias_fora']} dia{'s' if z['dias_fora'] > 1 else ''}" for z in dfora[:4]) + "."})
    k = {"t_med": med([z["t_med"] for z in comT]),
         "t_max": max((z for z in hoje if z["t_max"] is not None), key=lambda z: z["t_max"], default=None),
         "t_min": min((z for z in hoje if z["t_min"] is not None), key=lambda z: z["t_min"], default=None),
         "u_med": med([z["u_med"] for z in comU]), "u_max": max(comU, key=lambda z: z["u_med"], default=None),
         "orv_max": max(comO, key=lambda z: z["orvalho"], default=None),
         "fora": sum(1 for z in hoje if z["t_ok"] is False or z["u_ok"] is False), "zonas": len(hoje)}
    return {"ok": True, "url": bool(eqx_url()), "ibxs": ibxs, "dias": {"temp": d_temp, "ref": ref, "ini": ini, "fim": fim, "min": dmin, "n": len({x["dia"] for x in serie})},
            "faixa_t": EQX_T_FAIXA, "faixa_u": EQX_U_FAIXA, "u_rec": EQX_U_REC, "faixa_orv": EQX_ORV_FAIXA, "orv_max": EQX_ORV_MAX,
            "kpi": k, "zonas": hoje, "serie": serie, "insights": ins, "agenda": eqx_agenda_txt()}


def _eqx_q(req):
    try:
        dias = max(7, min(365, int(req.query_params.get("dias") or 30)))
    except ValueError:
        dias = 30
    data = lambda k: v if re.fullmatch(r"\d{4}-\d{2}-\d{2}", v := (req.query_params.get(k) or "").strip()) else None  # noqa: E731
    return (req.query_params.get("ibx") or "").strip()[:10], dias, data("ini"), data("fim")


async def eqx_energia_api(req):
    return j(await run_in_threadpool(eqx_energia, *_eqx_q(req)))


async def eqx_temperatura_api(req):
    return j(await run_in_threadpool(eqx_temperatura, *_eqx_q(req)))


async def eqx_dashboard_api(req):
    return j(await run_in_threadpool(eqx_dashboard, *_eqx_q(req)))


EQX_NOME_OK = re.compile(r"^[A-Za-z0-9 _:\-]{1,120}$")  # o que o portal da Equinix aceita no nome do relatório


async def eqx_config_api(req):
    if req.method == "GET":
        def ler():
            with closing(conectar()) as c:
                _eqx_tabelas(c)
                ult = {r["relatorio"]: dict(r) for r in c.execute("SELECT relatorio, MAX(gerado) AS gerado, COUNT(*) AS n FROM eqx_processados GROUP BY relatorio")}
                for r in c.execute("SELECT relatorio, MAX(gerado) AS gerado, COUNT(*) AS n FROM eqx_bruto GROUP BY relatorio"):
                    ult[r["relatorio"]] = dict(r)
            return [dict(x, fixo=x["id"] in EQX_FIXOS, ultimo=(ult.get(x["id"]) or {}).get("gerado"), arquivos=(ult.get(x["id"]) or {}).get("n") or 0) for x in eqx_lista_cfg()]
        conf = cfg()
        return j({"ok": True, "relatorios": await run_in_threadpool(ler), "credencial": eqx_url(),
                  "agenda": {k: conf.get(k, CFG_PADRAO[k]) for k in ("eqx_ativo", "eqx_modo", "eqx_intervalo_h", "eqx_dias", "eqx_horas")}})
    if (e := so_admin(req)):
        return erro(e, 403)
    b = await corpo(req)
    L, vistos, nomes = [], set(), set()
    for x in (b.get("relatorios") or [])[:30]:
        rid, rot, nome = str(x.get("id") or "").strip(), " ".join(str(x.get("rotulo") or "").split())[:60], " ".join(str(x.get("nome") or "").split())
        if rid not in EQX_FIXOS:
            if not nome and not rot:
                continue
            if not rot:
                return erro("Informe a descrição de cada relatório adicional.")
            rid = rid if re.fullmatch(r"x_[a-z0-9_]{1,40}", rid) else "x_" + (re.sub(r"[^a-z0-9]+", "_", _bz_norm(rot)).strip("_")[:30] or "rel")
            while rid in vistos:
                rid += "_2"
        if not EQX_NOME_OK.match(nome):
            return erro(f"Nome de relatório inválido em {rot or rid}: use letras, números, espaço e os caracteres - _ : (até 120).")
        if nome.casefold() in nomes:
            return erro(f"O relatório {nome} está repetido.")
        vistos.add(rid)
        nomes.add(nome.casefold())
        L.append({"id": rid, "rotulo": rot if rid not in EQX_FIXOS else next(p["rotulo"] for p in EQX_PADRAO if p["id"] == rid), "nome": nome})
    if not EQX_FIXOS <= vistos:
        return erro("Os 4 relatórios do Dashboard precisam ter nome.")
    try:
        ih = int(str(b.get("eqx_intervalo_h", 6)).strip())
    except ValueError:
        return erro("Intervalo de coleta inválido.")
    if not 1 <= ih <= 168:
        return erro("O intervalo de coleta deve ficar entre 1 e 168 horas.")
    modo = "agenda" if b.get("eqx_modo") == "agenda" else "intervalo"
    dias, horas = dom_agenda({"dom_dias": ",".join(str(x) for x in (b.get("eqx_dias") or [])), "dom_horas": ",".join(str(x) for x in (b.get("eqx_horas") or []))})
    brutos = [str(x).strip() for x in (b.get("eqx_horas") or []) if str(x).strip()]
    if len(horas) != len(set(brutos)):
        return erro("Horário inválido. Use o formato HH:MM, de 00:00 a 23:59.")
    if len(horas) > 24:
        return erro("Informe no máximo 24 horários.")
    if modo == "agenda" and (not dias or not horas):
        return erro("Na agenda, escolha ao menos um dia e um horário.")
    conf = cfg()
    agenda = {"eqx_ativo": "1" if b.get("eqx_ativo") else "0", "eqx_modo": modo, "eqx_intervalo_h": str(ih),
              "eqx_dias": ",".join(map(str, dias)) or conf.get("eqx_dias", CFG_PADRAO["eqx_dias"]), "eqx_horas": ",".join(horas) or conf.get("eqx_horas", CFG_PADRAO["eqx_horas"])}
    antes = {x["id"]: x["nome"] for x in eqx_lista_cfg()}
    cfg_salvar(dict(agenda, eqx_relatorios=json.dumps(L, ensure_ascii=False)))
    _eqx_agora.set()
    mud = {x["rotulo"]: x["nome"] for x in L if antes.get(x["id"]) != x["nome"]}
    rem = [k for k in antes if k not in vistos]
    auditar(req, "equinix", "alterou a configuração de relatórios da Equinix", "Equinix", {"alterados": mud, "removidos": rem, "agenda": agenda})
    return j({"ok": True})


async def eqx_coletar_api(req):
    if not pode(req, "operador"):
        return erro("Sem permissão.", 403)
    r = await run_in_threadpool(eqx_coletar)
    auditar(req, "equinix", "coletou relatórios da Equinix", "Equinix", {k: v.get("erro") or f"{v.get('relatorios', 0)} relatório(s), {v.get('linhas', 0)} linha(s)" for k, v in (r.get("relatorios") or {}).items()})
    return j(r) if r.get("ok") or any(v.get("relatorios") for v in (r.get("relatorios") or {}).values()) else erro(r.get("erro") or next((v["erro"] for v in r["relatorios"].values() if v.get("erro")), "Falha na coleta."))


# ---------------------------------------------------------------- Equinix › Mapa: planta da cage desenhada pelo usuário, com mapa de calor dos relatórios
EQX_MAPA_TIPOS = {"cab", "frio", "quente", "parede", "grade", "clausura", "porta", "sensor", "texto"}


def _eqx_mapa_layout(L):
    """Valida e normaliza o desenho: grade de cols x rows células e os itens posicionados nela."""
    if not isinstance(L, dict):
        raise ValueError("Desenho inválido.")
    cols, rows = int(L.get("cols") or 0), int(L.get("rows") or 0)
    if not (10 <= cols <= 160 and 8 <= rows <= 120):
        raise ValueError("Tamanho da planta fora do permitido (10 a 160 colunas, 8 a 120 linhas).")
    itens = []
    for x in (L.get("itens") or [])[:1500]:
        if not isinstance(x, dict) or x.get("tipo") not in EQX_MAPA_TIPOS:
            continue
        n = lambda k, lo, hi, p=1: max(lo, min(hi, int(round(float(x.get(k) or p)))))  # noqa: E731
        it = {"id": str(x.get("id") or "")[:20] or secrets.token_hex(4), "tipo": x["tipo"], "x": n("x", 0, cols - 1, 0), "y": n("y", 0, rows - 1, 0),
              "w": n("w", 1, cols), "h": n("h", 1, rows), "ref": str(x.get("ref") or "")[:80], "rot": str(x.get("rot") or "")[:60]}
        if it["tipo"] == "cab" and x.get("desc"):
            it["desc"] = str(x.get("desc"))[:120]  # descrição livre do rack, exibida na dica do mapa
        if it["tipo"] == "porta":
            it["lado"] = n("lado", 0, 3, 0)  # lado da dobradiça e da abertura quando a porta está numa grade
        itens.append(it)
    return {"cols": cols, "rows": rows, "itens": itens}


def _eqx_quem(req):
    u = getattr(req.state, "usuario", None)
    return u["usuario"] if u else ""


def eqx_mapas_lista():
    with closing(conectar()) as c:
        _eqx_tabelas(c)
        mapas = [dict(r) for r in c.execute("SELECT id, nome, ibx, cage, atualizado, por FROM eqx_mapas ORDER BY nome")]
        d = c.execute("SELECT MAX(dia) FROM eqx_cage").fetchone()[0]
        cages = [dict(r) for r in c.execute("SELECT cage, ibx FROM eqx_cage WHERE dia=? ORDER BY ibx, cage", [d])] if d else []
        dc = c.execute("SELECT MAX(dia) FROM eqx_cabinet").fetchone()[0]
        if dc:  # cages que só aparecem no relatório de cabinets
            vist = {x["cage"] for x in cages}
            cages += [dict(r) for r in c.execute("SELECT DISTINCT cage, ibx FROM eqx_cabinet WHERE dia=? ORDER BY ibx, cage", [dc]) if r["cage"] not in vist]
        cabs = {}
        for cg, cb in c.execute("SELECT DISTINCT cage, cabinet FROM eqx_cabinet WHERE dia=(SELECT MAX(dia) FROM eqx_cabinet) "
                                "UNION SELECT DISTINCT cage, cabinet FROM eqx_circuito WHERE dia=(SELECT MAX(dia) FROM eqx_circuito) AND cabinet IS NOT NULL"):
            cabs.setdefault(cg, []).append(cb)
    return {"ok": True, "mapas": mapas, "cages": cages, "cabs": {k: sorted(v) for k, v in cabs.items()}}


def eqx_mapa_dados(mid, dia=None):
    """Desenho do mapa e os valores de um dia: carga e consumo por cabinet, circuitos (uso e redundância) e temperatura/umidade das zonas do IBX."""
    with closing(conectar()) as c:
        _eqx_tabelas(c)
        m = c.execute("SELECT * FROM eqx_mapas WHERE id=?", [mid]).fetchone()
        if not m:
            return None
        m = dict(m)
        m["layout"] = json.loads(m["layout"])
        cage, ibx = m["cage"], m["ibx"]
        dias = sorted({r[0] for r in c.execute("SELECT DISTINCT dia FROM eqx_cabinet WHERE cage=? UNION SELECT DISTINCT dia FROM eqx_circuito WHERE cage=? "
                                                "UNION SELECT DISTINCT dia FROM eqx_amb WHERE ibx=?", [cage, cage, ibx])})[-365:]
        dia = dia if dia in dias else (dias[-1] if dias else None)
        ult = lambda t, w, a: c.execute(f"SELECT MAX(dia) FROM {t} WHERE {w} AND dia<=?", [*a, dia or "9999"]).fetchone()[0]  # noqa: E731
        d_cab, d_circ, d_amb = ult("eqx_cabinet", "cage=?", [cage]), ult("eqx_circuito", "cage=?", [cage]), ult("eqx_amb", "ibx=?", [ibx])
        cabs = {r["cabinet"]: dict(r) for r in c.execute("SELECT cabinet, usable_kva, pri_kva, red_kva, avg_kva, avg_pct, peak_kva, peak30_kva, peak30_pct, kwh FROM eqx_cabinet "
                                                          "WHERE cage=? AND dia=?", [cage, d_cab])} if d_cab else {}
        circ = [dict(r) for r in c.execute("SELECT cabinet, lado, draw_kva, usable_kva, draw_usable_pct FROM eqx_circuito WHERE cage=? AND dia=?", [cage, d_circ])] if d_circ else []
        zonas = {r["zona"]: dict(r) for r in c.execute("SELECT zona, ibx, t_med, t_min, t_max, u_med FROM eqx_amb WHERE ibx=? AND dia=?", [ibx, d_amb])} if d_amb else {}
        todos_cab = sorted({r[0] for r in c.execute("SELECT DISTINCT cabinet FROM eqx_cabinet WHERE cage=? UNION SELECT DISTINCT cabinet FROM eqx_circuito WHERE cage=? AND cabinet IS NOT NULL",
                                                     [cage, cage])})
        todas_z = sorted({r[0] for r in c.execute(f"SELECT DISTINCT zona FROM eqx_amb WHERE ibx=? AND {EQX_ATU_ZONA}", [ibx])})
    G = {}
    for x in circ:
        g = G.setdefault(x["cabinet"], {"pri": 0.0, "red": 0.0, "cap_pri": 0.0, "cap_red": 0.0, "max_pct": 0.0, "n": 0})
        lado = "red" if str(x.get("lado") or "").lower().startswith("red") else "pri"
        g[lado] += x.get("draw_kva") or 0
        g["cap_" + lado] += x.get("usable_kva") or 0
        g["max_pct"] = max(g["max_pct"], x.get("draw_usable_pct") or 0)
        g["n"] += 1
    for k, g in G.items():
        cap = min(g["cap_pri"], g["cap_red"]) if g["cap_pri"] and g["cap_red"] else 0
        g["redund_pct"] = round((g["pri"] + g["red"]) * 100 / cap, 1) if cap else None
        cabs.setdefault(k, {"cabinet": k})["circ"] = g
    for z in zonas.values():
        z.update(t_med=_f2c(z["t_med"]), t_min=_f2c(z["t_min"]), t_max=_f2c(z["t_max"]))
        z["orvalho"] = eqx_orvalho(z["t_med"], z["u_med"])
    return {"ok": True, "mapa": m, "dias": dias, "dia": dia, "fontes": {"cabinet": d_cab, "circuito": d_circ, "ambiente": d_amb},
            "cabinets": cabs, "zonas": zonas, "lista_cab": todos_cab, "lista_zonas": todas_z,
            "faixa_t": EQX_T_FAIXA, "faixa_u": EQX_U_FAIXA, "u_rec": EQX_U_REC}


async def eqx_mapas_api(req):
    if req.method == "GET":
        return j(await run_in_threadpool(eqx_mapas_lista))
    if not pode(req, "operador"):
        return erro("Sem permissão.", 403)
    b = await corpo(req)
    nome = " ".join(str(b.get("nome") or "").split())[:60]
    cage, ibx = str(b.get("cage") or "").strip()[:40], str(b.get("ibx") or "").strip()[:10]
    if not nome or not cage:
        return erro("Informe o nome e a cage do mapa.")
    try:
        lay = _eqx_mapa_layout(b.get("layout"))
    except (ValueError, TypeError) as ex:
        return erro(str(ex) if isinstance(ex, ValueError) else "Desenho inválido.")
    txt = json.dumps(lay, ensure_ascii=False, separators=(",", ":"))
    if len(txt) > 400_000:
        return erro("Desenho grande demais.")
    mid = b.get("id")
    with closing(conectar()) as c, c:
        _eqx_tabelas(c)
        if mid:
            if not c.execute("SELECT 1 FROM eqx_mapas WHERE id=?", [mid]).fetchone():
                return erro("Mapa não encontrado.", 404)
            c.execute("UPDATE eqx_mapas SET nome=?, ibx=?, cage=?, layout=?, atualizado=?, por=? WHERE id=?", [nome, ibx, cage, txt, agora(), _eqx_quem(req), mid])
        else:
            mid = c.execute("INSERT INTO eqx_mapas(nome, ibx, cage, layout, atualizado, por) VALUES(?,?,?,?,?,?)", [nome, ibx, cage, txt, agora(), _eqx_quem(req)]).lastrowid
    auditar(req, "equinix", "salvou o mapa da cage", nome, {"cage": cage, "itens": len(lay["itens"]), "grade": f"{lay['cols']}x{lay['rows']}"})
    return j({"ok": True, "id": mid})


async def eqx_mapa_api(req):
    mid = int(req.path_params["mid"])
    if req.method == "DELETE":
        if not pode(req, "operador"):
            return erro("Sem permissão.", 403)
        with closing(conectar()) as c, c:
            _eqx_tabelas(c)
            r = c.execute("SELECT nome FROM eqx_mapas WHERE id=?", [mid]).fetchone()
            if not r:
                return erro("Mapa não encontrado.", 404)
            c.execute("DELETE FROM eqx_mapas WHERE id=?", [mid])
        auditar(req, "equinix", "excluiu o mapa da cage", r[0])
        return j({"ok": True})
    dia = (req.query_params.get("dia") or "").strip()
    d = await run_in_threadpool(eqx_mapa_dados, mid, dia if re.fullmatch(r"\d{4}-\d{2}-\d{2}", dia) else None)
    return j(d) if d else erro("Mapa não encontrado.", 404)


# ---------------------------------------------------------------- Busca geral (campo do menu)
BUSCA_MAX = 6  # por grupo


def _bz_norm(t):
    t = unicodedata.normalize("NFKD", str(t or "")).encode("ascii", "ignore").decode().lower()
    return t


def _bz_cache(tipo, f):
    """Só o que já está em memória: a busca nunca dispara consulta nova no APIC."""
    c = _aci_bgp_cache.get((tipo, f["id"]))
    return c[1] if c else None


def busca_geral(q, admin):
    qn = _bz_norm(q).strip()
    termos = [t for t in qn.split() if t]
    bate = lambda *campos: all(t in _bz_norm(" ".join(str(x) for x in campos if x not in (None, "NA"))) for t in termos)  # noqa: E731
    G = {}

    def add(g, item):
        L = G.setdefault(g, {"total": 0, "itens": []})
        L["total"] += 1
        if len(L["itens"]) < BUSCA_MAX:
            L["itens"].append(item)
    for f in aci_fabrics():
        bgp = _bz_cache("bgp", f) or {}
        for i, p in enumerate(bgp.get("peers") or []):
            if bate(p.get("peer"), p.get("descricao"), p.get("nome"), p.get("alias"), p.get("asn"), p.get("node_nome"), p.get("l3out"), p.get("tenant")):
                nome = p.get("descricao") if p.get("descricao") not in (None, "NA", "") else (p.get("nome") if p.get("nome") not in (None, "NA") else "")
                add("bgp", {"t": f"{nome + ' · ' if nome else ''}{p.get('peer')}", "s": f"{p.get('node_nome')} · AS {p.get('asn')} · {f['nome']}",
                            "tag": p.get("status"), "st": "ok" if p.get("up") else "fa", "fid": f["id"], "peer": p.get("peer"), "i": i})
        inv = _bz_cache("inv", f) or {}
        for n in inv.get("nodes") or []:
            if bate(n.get("node_nome"), n.get("serial"), n.get("endereco"), n.get("modelo"), "node " + str(n.get("node"))):
                add("switch", {"t": n.get("node_nome"), "s": f"Node {n.get('node')} · {n.get('role')} · {n.get('modelo')} · {n.get('serial')} · {f['nome']}",
                               "tag": n.get("estado_fabric"), "st": "ok" if n.get("estado_fabric") == "active" else "" if n.get("role") == "controller" else "fa",
                               "fid": f["id"], "node": n.get("node"), "role": n.get("role")})
        ifs = _bz_cache("if", f) or {}
        for t in ifs.get("ifs") or []:
            if bate(t.get("device"), t.get("interface"), t.get("descricao"), t.get("mac"), t.get("lldp"), t.get("cdp")) and (
                    any(x in _bz_norm(" ".join(str(t.get(k) or "") for k in ("descricao", "mac", "lldp", "cdp"))) for x in termos) or len(termos) > 1):
                add("interface", {"t": f"{t.get('device')} · {t.get('interface')}", "s": f"Description: {t.get('descricao')} · {t.get('velocidade')} · {f['nome']}",
                                  "tag": t.get("oper"), "st": "ok" if t.get("oper") == "up" else "fa" if t.get("admin") == "up" else "",
                                  "fid": f["id"], "node": t.get("node"), "iface": t.get("interface")})
        trx = _bz_cache("trx", f) or {}
        for t in trx.get("trx") or []:
            if bate(t.get("serial"), t.get("pid"), t.get("node_nome"), t.get("interface")) and any(x in _bz_norm(f"{t.get('serial')} {t.get('pid')}") for x in termos):
                ruim = t.get("oper") == "up" and t.get("dom") in ("alarm", "warning")
                add("trx", {"t": f"{t.get('pid')} · {t.get('serial')}", "s": f"{t.get('node_nome')} · {t.get('interface')} · {f['nome']}",
                            "tag": ("óptica em alarme" if t.get("dom") == "alarm" else "óptica em atenção") if ruim else t.get("oper"),
                            "st": ("fa" if t.get("dom") == "alarm" else "al") if ruim else "ok" if t.get("oper") == "up" else "",
                            "fid": f["id"], "node": t.get("node"), "iface": t.get("interface")})
    with closing(conectar()) as c:
        for r in c.execute("SELECT c.id, c.nome, c.operadora, c.designacao, c.velocidade, c.host, c.equipamento, c.interface, c.papel, c.ligado, g.nome AS grupo, g.site "
                           "FROM circuitos c JOIN grupos g ON g.id=c.grupo_id ORDER BY g.ordem, g.nome, c.nome"):
            if bate(r["nome"], r["operadora"], r["designacao"], r["host"], r["equipamento"], r["interface"], r["grupo"], r["site"]):
                add("link", {"t": f"{r['operadora'] + ' · ' if r['operadora'] else ''}{r['nome']}", "s": f"Grupo {r['grupo']} · {r['equipamento'] or r['host']} {r['interface']}"
                             + (f" · designação {r['designacao']}" if r["designacao"] else ""), "tag": "ligado" if r["ligado"] else "desligado",
                             "st": "ok" if r["ligado"] else "fa", "id": r["id"]})
        for r in c.execute("SELECT id, nome, host, site FROM f5_devices ORDER BY nome"):
            if bate(r["nome"], r["host"], r["site"]):
                add("f5", {"t": r["nome"], "s": f"BIG-IP · {r['host']}{' · ' + r['site'] if r['site'] else ''}", "id": r["id"]})
        for r in c.execute("SELECT id, nome, criado_por, status FROM f5_mudancas ORDER BY id DESC LIMIT 500"):
            if bate(r["nome"], r["criado_por"]):
                add("f5", {"t": r["nome"] or f"Mudança {r['id']}", "s": f"Mudança F5 · {r['status']} · {r['criado_por'] or ''}", "mud": r["id"]})
        for r in c.execute("SELECT nome, host FROM dns_servidores ORDER BY nome"):
            if bate(r["nome"], r["host"]):
                add("dns", {"t": r["nome"], "s": f"Servidor DNS · {r['host']}"})
        for r in c.execute("SELECT dominio, provedor, expira, status_desc FROM dominios ORDER BY dominio"):
            if bate(r["dominio"]):
                add("dominio", {"t": r["dominio"], "s": f"{r['provedor']} · {r['status_desc'] or ''}{' · expira ' + r['expira'][:10] if r['expira'] else ''}", "dominio": r["dominio"]})
        try:  # Equinix: cages, cabinets (com a descrição do mapa), circuitos, zonas e mapas do último relatório
            noref = {}  # cabinet -> (id do mapa, descrição)
            for r in c.execute("SELECT id, nome, cage, layout FROM eqx_mapas ORDER BY nome"):
                if bate(r["nome"], r["cage"]):
                    add("eqx", {"t": r["nome"], "s": f"Mapa da cage {r['cage']}", "tipo": "mapa", "mapa": r["id"]})
                try:
                    for it in json.loads(r["layout"] or "{}").get("itens") or []:
                        if it.get("tipo") == "cab" and it.get("ref"):
                            noref[it["ref"]] = (r["id"], it.get("desc") or "")
                except (ValueError, TypeError):
                    pass
            ult = lambda t: (c.execute(f"SELECT MAX(dia) FROM {t}").fetchone() or [None])[0]  # noqa: E731
            d_ = ult("eqx_cage")
            for r in c.execute("SELECT ibx, cage, asset, serial, peak30_pct, kwh FROM eqx_cage WHERE dia=? ORDER BY cage", [d_]) if d_ else []:
                if bate(r["cage"], r["ibx"], r["asset"], r["serial"]):
                    add("eqx", {"t": r["cage"], "s": f"Cage · {r['ibx'] or ''} · contrato {(r['peak30_pct'] or 0):.1f}% no pico de 30 dias · {(r['kwh'] or 0):.0f} kWh no dia".replace(".", ",", 1),
                                "tipo": "cage", "cage": r["cage"]})
            d_ = ult("eqx_cabinet")
            for r in c.execute("SELECT ibx, cage, cabinet, peak30_pct FROM eqx_cabinet WHERE dia=? ORDER BY cabinet", [d_]) if d_ else []:
                mp, ds = noref.get(r["cabinet"], (None, ""))
                if bate(r["cabinet"], r["cage"], r["ibx"], ds):
                    pct = f"{(r['peak30_pct'] or 0):.1f}".replace(".", ",")
                    add("eqx", {"t": r["cabinet"], "s": f"Cabinet · {ds + ' · ' if ds else ''}pico de 30 dias {pct}% do Usable kVA",
                                "tipo": "cabinet", "cage": r["cage"], "ref": r["cabinet"], "mapa": mp,
                                "tag": "alto" if (r["peak30_pct"] or 0) >= 80 else None, "st": "fa" if (r["peak30_pct"] or 0) >= 80 else ""})
            d_ = ult("eqx_circuito")
            for r in c.execute("SELECT cage, cabinet, serial, painel, circuito, lado, descricao, draw_usable_pct FROM eqx_circuito WHERE dia=? ORDER BY cabinet, lado", [d_]) if d_ else []:
                if bate(r["serial"], r["circuito"], r["painel"], r["descricao"], r["cabinet"], r["lado"]) and (
                        any(x in _bz_norm(" ".join(str(r[k] or "") for k in ("serial", "circuito", "painel", "descricao"))) for x in termos) or len(termos) > 1):
                    u = r["draw_usable_pct"] or 0
                    add("eqx", {"t": f"{r['cabinet']} · {r['lado'] or 'circuito'}", "s": f"Circuito · serial {r['serial']} · painel {r['painel'] or '-'} · uso {str(round(u, 1)).replace('.', ',')}% do Usable kVA",
                                "tipo": "circuito", "cage": r["cage"], "serial": r["serial"], "tag": "acima de 80%" if u >= 80 else None, "st": "fa" if u >= 80 else ""})
            d_ = ult("eqx_temp")
            for r in c.execute("SELECT ibx, zona, t_med, u_med FROM eqx_temp WHERE dia=? ORDER BY zona", [d_]) if d_ else []:
                if bate(r["zona"], r["ibx"]):
                    tc = (r["t_med"] - 32) * 5 / 9 if r["t_med"] is not None else None
                    add("eqx", {"t": r["zona"], "s": "Zona de temperatura · " + (r["ibx"] or "") + (f" · {str(round(tc, 1)).replace('.', ',')} °C" if tc is not None else "")
                                + (f" · {str(round(r['u_med'], 1)).replace('.', ',')}%" if r["u_med"] is not None else ""), "tipo": "zona", "zona": r["zona"]})
        except sqlite3.Error:
            pass
        nomes = {r["asn"]: r["nome"] for r in c.execute("SELECT asn, nome FROM lg_nomes")}
        for o in lg_lista_objs():
            nm = nomes.get(o["id"], "") if o["tipo"] == "asn" else ""
            if bate(o["chave"].replace("P:", ""), o["rotulo"], nm):
                add("lg", {"t": (f"AS{o['id']}" if o["tipo"] == "asn" else o["id"]), "s": " · ".join(x for x in (o["rotulo"], nm, "ASN" if o["tipo"] == "asn" else "Prefixo / IP") if x)})
        if admin and len(qn) >= 3:
            ini = (datetime.now(FUSO) - timedelta(days=7)).strftime("%Y-%m-%d %H:%M:%S")
            like = f"%{q.strip()}%"
            for r in c.execute("SELECT quando, usuario, categoria, acao, alvo FROM auditoria WHERE quando >= ? AND (acao LIKE ? OR alvo LIKE ? OR usuario LIKE ? OR detalhe LIKE ?) "
                               "ORDER BY quando DESC LIMIT 5", (ini, like, like, like, like)):
                add("log", {"t": f"{r['quando'][8:10]}/{r['quando'][5:7]} {r['quando'][11:16]} · {r['acao']}", "s": f"sistema · {r['usuario'] or '-'} · {r['categoria']}{' · ' + r['alvo'] if r['alvo'] else ''}", "fonte": "sistema"})
    if len(qn) >= 3:
        s_ = syslog_db()
        if s_:
            try:
                with closing(s_):
                    ini = (datetime.now(FUSO) - timedelta(days=7)).strftime("%Y-%m-%d %H:%M:%S")
                    like = f"%{q.strip()}%"
                    for r in s_.execute("SELECT quando, ip, equipamento, regra, linha FROM eventos WHERE quando >= ? AND (equipamento LIKE ? OR ip LIKE ? OR regra LIKE ? OR linha LIKE ?) "
                                        "ORDER BY quando DESC LIMIT 5", (ini, like, like, like, like)):
                        add("log", {"t": f"{r['quando'][8:10]}/{r['quando'][5:7]} {r['quando'][11:16]} · {r['regra'] or 'syslog'}", "s": f"syslog · {r['equipamento'] or r['ip']} · {(r['linha'] or '')[:140]}",
                                    "fonte": "syslog", "host": r["equipamento"] or "", "ip": r["ip"] or "", "dia": r["quando"][:10]})
            except sqlite3.Error:
                pass
    return G


async def busca_api(req):
    q = (req.query_params.get("q") or "").strip()[:80]
    if len(q) < 2:
        return j({"ok": True, "q": q, "grupos": {}})
    return j({"ok": True, "q": q, "grupos": await run_in_threadpool(busca_geral, q, pode(req, "admin"))})


async def aci_portas_api(req):
    f = next((x for x in aci_fabrics() if x["id"] == req.query_params.get("id")), None)
    if not f:
        return erro("Fabric não encontrado.", 404)
    return j({"ok": True, **(await run_in_threadpool(aci_portas_resumo, f, req.query_params.get("forcar") == "1"))})


async def aci_switches_api(req):
    """Lista de switches (spine e leaf) de todos os fabrics, para a busca da visão de switch."""
    def q():
        L = []
        for f in aci_fabrics():
            r = aci_inv_fabric(f)
            L += [{"fid": f["id"], "fabric": f["nome"], "node": n["node"], "nome": n["node_nome"], "role": n["role"], "modelo": n["modelo"], "estado": n["estado_fabric"]}
                  for n in r.get("nodes") or [] if n["role"] in ("spine", "leaf")]
        return L
    return j({"ok": True, "switches": await run_in_threadpool(q)})


async def aci_inv_api(req):
    fabs = aci_fabrics()
    forcar = req.query_params.get("forcar") == "1"
    if (fid := req.query_params.get("id")):
        f = next((x for x in fabs if x["id"] == fid), None)
        if not f:
            return erro("Fabric não encontrado.", 404)
        return j({"ok": True, "fabric": await run_in_threadpool(aci_inv_fabric, f, forcar), "ttl": ACI_INV_TTL})
    from concurrent.futures import ThreadPoolExecutor

    def todos():
        if not fabs:
            return []
        with ThreadPoolExecutor(max_workers=min(8, len(fabs))) as ex:
            return list(ex.map(lambda f: aci_inv_fabric(f, forcar), fabs))
    R = await run_in_threadpool(todos)
    return j({"ok": True, "fabrics": R, "total": sum(len(f["nodes"]) for f in R), "ttl": ACI_INV_TTL})


async def aci_bgp_api(req):
    fabs = aci_fabrics()
    forcar = req.query_params.get("forcar") == "1"
    if (fid := req.query_params.get("id")):  # um fabric só: a tela pede cada um em paralelo e mostra conforme chegam
        f = next((x for x in fabs if x["id"] == fid), None)
        if not f:
            return erro("Fabric não encontrado.", 404)
        return j({"ok": True, "fabric": await run_in_threadpool(aci_bgp_fabric, f, forcar), "ttl": ACI_BGP_TTL})
    from concurrent.futures import ThreadPoolExecutor

    def todos():
        if not fabs:
            return []
        with ThreadPoolExecutor(max_workers=min(8, len(fabs))) as ex:
            return list(ex.map(lambda f: aci_bgp_fabric(f, forcar), fabs))
    R = await run_in_threadpool(todos)
    up = sum(1 for f in R for p in f["peers"] if p["up"])
    tot = sum(len(f["peers"]) for f in R)
    return j({"ok": True, "fabrics": R, "total": tot, "up": up, "down": tot - up, "ttl": ACI_BGP_TTL, "conta_ok": all(aci_credenciais())})


async def aci_fabrics_api(req):
    if req.method == "GET":
        return j({"ok": True, "fabrics": aci_fabrics(), "conta_ok": all(aci_credenciais())})
    if (e := so_admin(req)):
        return erro(e, 403)
    b = await corpo(req)
    L, nomes = [], set()
    for x in (b.get("fabrics") or [])[:20]:
        nome = re.sub(r"\s+", " ", str(x.get("nome") or "")).strip()[:60]
        if not nome:
            return erro("Todo fabric precisa de um nome.")
        if nome.lower() in nomes:
            return erro(f"Nome repetido: {nome}.")
        nomes.add(nome.lower())
        apics = [a.strip() for a in re.split(r"[,;\s]+", str(x.get("apics") or "")) if a.strip()]
        if not apics:
            return erro(f"Informe ao menos um APIC em {nome}.")
        if len(apics) > 5:
            return erro(f"No máximo 5 APICs por fabric ({nome}).")
        try:
            apics = [ferr_alvo(a) for a in apics]
            porta = int(x.get("porta") or 443)
        except ValueError as ex:
            return erro(f"{nome}: {ex}")
        if not 1 <= porta <= 65535:
            return erro(f"Porta inválida em {nome}.")
        fid = str(x.get("id") or "") if re.fullmatch(r"[a-f0-9]{12}", str(x.get("id") or "")) else secrets.token_hex(6)
        L.append({"id": fid, "nome": nome, "apics": ", ".join(apics), "porta": porta})
    cfg_salvar({"aci_fabrics": json.dumps(L, ensure_ascii=False)})
    for k in list(_aci_bgp_cache):
        if k[1] not in {f["id"] for f in L}:
            _aci_bgp_cache.pop(k, None)
    auditar(req, "aci", "alterou os fabrics do ACI", "", {"fabrics": [f"{f['nome']} ({f['apics']})" for f in L]})
    return j({"ok": True, "fabrics": L})


def aci_simplificar(item):
    """{"bgpPeerEntry": {"attributes": {...}, "children": [...]}} -> {"classe": "bgpPeerEntry", ...atributos, children: [...]}"""
    if not isinstance(item, dict) or not item:
        return item
    k, v = next(iter(item.items()))
    v = v if isinstance(v, dict) else {}
    d = {"classe": k, **(v.get("attributes") or {})}
    if v.get("children"):
        d["children"] = [aci_simplificar(x) for x in v["children"]]
    return d


def aci_rodar(host, porta, cmds):
    """Mesmo formato do SSH: (results, erro_conexao, prompt). Cada result traz total e items (atributos já achatados)."""
    import urllib.parse
    try:
        cookie = aci_login(host, porta)
    except ValueError as ex:
        return [], str(ex), ""
    res = []
    for cmd in cmds:
        t0 = time.time()
        url = f"https://{host}:{porta}" + urllib.parse.quote(cmd, safe="/?=&,:()._-[]|%'")
        try:
            st, d, msg = _aci_http(url, cookie=cookie)
            if st == 403 and "token" in (msg or "").lower():  # cookie venceu: entra de novo uma vez
                cookie = aci_login(host, porta, forcar=True)
                st, d, msg = _aci_http(url, cookie=cookie)
        except ValueError as ex:
            res.append({"command": cmd, "lines": [], "total": 0, "items": [], "error": str(ex), "duracao_ms": int((time.time() - t0) * 1000)})
            continue
        except Exception as ex:
            res.append({"command": cmd, "lines": [], "total": 0, "items": [], "error": _aci_erro_rede(ex, host), "duracao_ms": int((time.time() - t0) * 1000)})
            continue
        if st != 200:
            res.append({"command": cmd, "lines": [], "total": 0, "items": [], "error": f"APIC respondeu HTTP {st}: {msg}".strip(), "duracao_ms": int((time.time() - t0) * 1000)})
            continue
        bruto = (d or {}).get("imdata") or []
        itens = [aci_simplificar(x) for x in bruto[:ACI_MAX_ITENS]]
        try:
            total = int((d or {}).get("totalCount") or len(bruto))
        except ValueError:
            total = len(bruto)
        r = {"command": cmd, "lines": [], "total": total, "items": itens, "error": None, "duracao_ms": int((time.time() - t0) * 1000)}
        if len(bruto) > ACI_MAX_ITENS:
            r["truncado"] = True
        res.append(r)
    return res, None, "APIC"


async def _api_um_host(rota, host, porta, cmds):
    extra = {}
    async with _api_sem:
        t0 = time.time()
        h_ssh, p_ssh = api_separa_porta(host, porta)
        if rota["fabricante"] == "aci":
            res, erro_con, prompt = await run_in_threadpool(aci_rodar, h_ssh, p_ssh, cmds)
        elif rota["fabricante"] == "aruba":
            mac = rota.get("_valores", {}).get(rota.get("opcoes", {}).get("var_mac", "mac"), "")
            res, erro_con, prompt, extra = await run_in_threadpool(aruba_rodar, h_ssh, p_ssh, cmds, mac)
            if any("global-user-table" in r["command"] for r in res):  # sessões interpretadas, como na API Tech Redes
                sess = [x for r in res if "global-user-table" in r["command"] for x in map(aruba_linha_usuario, r["lines"]) if x]
                extra.update({"connected": bool(sess), "multiple_sessions": len(sess) > 1, "sessions": sess})
        else:
            res, erro_con, prompt = await run_in_threadpool(api_ssh, rota["fabricante"], h_ssh, p_ssh, cmds)
    dur = int((time.time() - t0) * 1000)
    con_ms = None if erro_con else max(0, dur - sum(r.get("duracao_ms", 0) for r in res))
    if erro_con:
        res = [{"command": c, "lines": [], "error": erro_con, "duracao_ms": 0} for c in cmds]
    falhas = sum(1 for r in res if r["error"])
    if extra.get("nao_encontrado"):
        falhas = max(falhas, 1)
    d = {"ok": not erro_con and falhas == 0, "host": host, "equipamento": prompt.rstrip("#>$ ") if prompt else "",
         "duracao_ms": dur, **({"conexao_ms": con_ms} if con_ms is not None else {}), **extra, "results": res}
    if erro_con:
        d["erro"] = erro_con
    elif extra.get("erro"):
        pass
    elif falhas:
        d["erro"] = f"{falhas} de {len(cmds)} comandos com erro."
    return d


async def api_rodar(rota, dados, req, quem, origem):
    """Executa a API e devolve (status_http, corpo). Usado pela rota externa e pelo botão Testar.
    Um equipamento: {ok, host, results...} (formato da API Tech Redes). Vários: {ok, hosts, equipamentos:[{host, results...}]}."""
    global _api_sem
    err, hosts, porta, cmds = api_preparar(rota, dados)
    if err:
        return 422, {"ok": False, "erro": err}
    if _api_sem is None:
        _api_sem = asyncio.Semaphore(API_PARALELO)
    t0 = time.time()
    try:
        por_host = await asyncio.wait_for(asyncio.gather(*[_api_um_host(rota, h, porta, cmds) for h in hosts]),
                                          timeout=max(240, 60 * len(hosts) / API_PARALELO + 180))
    except asyncio.TimeoutError:
        return 504, {"ok": False, "erro": "A chamada passou do tempo limite."}
    dur = int((time.time() - t0) * 1000)
    ok = all(x["ok"] for x in por_host)
    with _db_lock, closing(conectar()) as c, c:
        c.execute("UPDATE api_rotas SET chamadas=COALESCE(chamadas,0)+1, ultima_chamada=? WHERE id=?", (agora(), rota["id"]))
    auditar(req, "api", "chamou API", rota["caminho"],
            {"hosts": hosts, "comandos": len(cmds), "com_erro": [x["host"] for x in por_host if not x["ok"]],
             "duracao_ms": dur,
             **({"erros": {x["host"]: x["erro"] for x in por_host if x.get("erro")}} if not ok else {})},
            resultado="ok" if ok else "falhou", usuario=quem, origem=origem)
    if len(por_host) == 1:
        return (404 if por_host[0].get("nao_encontrado") else 200), {"api": rota["slug"], **por_host[0]}
    corpo_r = {"ok": ok, "api": rota["slug"], "duracao_ms": dur, "hosts": hosts, "equipamentos": por_host}
    if not ok:
        corpo_r["erro"] = f"{sum(1 for x in por_host if not x['ok'])} de {len(hosts)} equipamentos com erro."
    return 200, corpo_r


def api_token_do_pedido(req):
    h = req.headers.get("authorization", "")
    if h.lower().startswith("bearer "):
        return h[7:].strip()
    return (req.headers.get("x-api-key") or "").strip()


def api_token_valido(req):
    """(token_row ou None, erro, status)."""
    ip = ip_cliente(req)
    chave = "apitoken:" + ip
    if bloqueado(chave):
        return None, "Muitas tentativas com token inválido. Aguarde alguns minutos.", 429
    tok = api_token_do_pedido(req)
    if not tok:
        return None, "Envie o token no cabeçalho Authorization: Bearer <token> (ou X-API-Key).", 401
    with closing(conectar()) as c:
        t = c.execute("SELECT * FROM api_tokens WHERE token_hash=? AND ativo=1", (tok_hash(tok),)).fetchone()
    if not t:
        registra_falha(chave)
        auditar(req, "api", "token inválido recusado", req.url.path, resultado="falhou", usuario="?", origem="token", sev="aviso")
        return None, "Token inválido ou revogado.", 401
    limpa_falha(chave)
    with _db_lock, closing(conectar()) as c, c:
        c.execute("UPDATE api_tokens SET usos=COALESCE(usos,0)+1, ultimo_uso=?, ultimo_ip=? WHERE id=?", (agora(), ip, t["id"]))
    return dict(t), None, None


def api_rota_por_slug(slug):
    with closing(conectar()) as c:
        r = c.execute("SELECT * FROM api_rotas WHERE slug=?", (slug,)).fetchone()
    return api_rota_dict(r) if r else None


async def api_externa(req):
    t, err, st = api_token_valido(req)
    if not t:
        return j({"ok": False, "erro": err}, st)
    rota = api_rota_por_slug(req.path_params["slug"])
    if not rota or not rota["ativo"]:
        return j({"ok": False, "erro": "API não encontrada (ou desativada)."}, 404)
    st, corpo_r = await api_rodar(rota, await corpo(req), req, f"token:{t['nome']}", "token")
    return j(corpo_r, st)


def _api_quem_pode_ler(req):
    """Token válido ou sessão logada. Retorna erro (str, status) ou None."""
    if usuario_da_sessao(req.cookies.get(COOKIE)):
        return None
    t, err, st = api_token_valido(req)
    return None if t else (err, st)


def api_openapi_doc(base=""):
    with closing(conectar()) as c:
        rotas = [api_rota_dict(r) for r in c.execute("SELECT * FROM api_rotas WHERE ativo=1 ORDER BY slug")]
    res_cmd = {"type": "object", "properties": {"command": {"type": "string"}, "lines": {"type": "array", "items": {"type": "string"}},
                                                 "error": {"type": ["string", "null"]}, "duracao_ms": {"type": "integer"}}}
    paths = {}
    for r in rotas:
        aruba_env = r["fabricante"] == "aruba" and not r["hosts"] and os.environ.get("ARUBA_MC_HOST")
        fixos = r["hosts"] or ([os.environ["ARUBA_MC_HOST"].strip()] if aruba_env else [])
        dh = ("Opcional: sem ele roda nos equipamentos da API (" + ", ".join(fixos) + ")." if fixos else "IP ou nome do equipamento.")
        if fixos and not r["host_livre"]:
            dh += " Só aceita esses equipamentos."
        props = {"host": {"type": "string", "description": dh, "examples": [fixos[0] if fixos else "192.168.0.1"]},
                 "hosts": {"type": "array", "items": {"type": "string"}, "examples": [["192.168.0.1", "192.168.0.2"]],
                           "description": "Opcional: vários equipamentos de uma vez (cada um vira um item em \"equipamentos\" na resposta). Use host OU hosts."},
                 "porta": {"type": "integer", "default": 443 if r["fabricante"] == "aci" else 22}}
        for v, m in r["variaveis"].items():
            props[v] = {"type": "string", "description": m.get("descricao") or API_TIPOS_VAR[m["tipo"]][0],
                        "examples": [m.get("exemplo") or API_TIPOS_VAR[m["tipo"]][2]]}
        exemplo = {} if r["fabricante"] == "aruba" and fixos else {"host": fixos[0] if fixos else "192.168.0.1"}  # corpo pré-preenchido no Swagger
        for v, m in r["variaveis"].items():
            exemplo[v] = m.get("exemplo") or API_TIPOS_VAR[m["tipo"]][2]
        paths[r["caminho"]] = {"post": {
            "summary": r["nome"], "description": (r["descricao"] + "\n\n" if r["descricao"] else "") + ("Consultas no APIC (GET; cada result traz total e items com os atributos):\n" if r["fabricante"] == "aci" else "Comandos:\n") + "\n".join(f"- `{x}`" for x in r["comandos"]),
            "operationId": r["slug"].replace("-", "_"), "tags": ["Consultas ACI (APIC)" if r["fabricante"] == "aci" else "Consultas (show)"], "security": [{"token": []}],
            "requestBody": {"required": True, "content": {"application/json": {"example": exemplo, "schema": {
                "type": "object", "required": [*([] if fixos else ["host"]), *r["variaveis"].keys()], "properties": props}}}},
            "responses": {"200": {"description": "Saída de cada comando", "content": {"application/json": {"schema": {
                "type": "object", "properties": {"ok": {"type": "boolean"}, "api": {"type": "string"}, "host": {"type": "string"},
                                                 "equipamento": {"type": "string"},
                                                 "duracao_ms": {"type": "integer"}, "erro": {"type": "string"},
                                                 "results": {"type": "array", "items": res_cmd},
                                                 "hosts": {"type": "array", "items": {"type": "string"}, "description": "só com vários equipamentos"},
                                                 "equipamentos": {"type": "array", "description": "só com vários equipamentos: um item por host, com host/ok/erro/results",
                                                                  "items": {"type": "object"}}}}}}},
                          "401": {"description": "Token ausente ou inválido"}, "422": {"description": "Campos inválidos"},
                          "429": {"description": "Ocupado / muitas tentativas"}}}}
    for k, (nome, desc, _, _, _) in LOGS_ROTAS.items():
        paths["/api/x/logs/" + k] = {"get": {"summary": nome, "description": desc + " Mais recentes primeiro (até 5000). Só tokens liberados em Administração › Logs API.",
                                              "operationId": "logs_" + k.replace("-", "_"), "tags": ["Logs"], "security": [{"token": []}],
                                              "responses": {"200": {"description": "{ok, nome, quantidade, tem_mais, itens:[{tipo, id, quando, categoria, acao, usuario, ip, alvo, resultado, detalhe}]}"},
                                                            "401": {"description": "Token ausente ou inválido"}, "403": {"description": "Token sem permissão de logs ou Logs API desligada"}}}}
    sx_par = {  # parâmetros de query de cada rota de syslog
        "eventos": ["horas", "de", "ate", "sev", "regra", "ip", "equipamento", "depois_id", "limite"],
        "impacto": ["horas", "de", "ate", "limite"], "resumo": ["horas"], "bruto": ["dia", "de", "ate", "ip", "equipamento", "q", "limite"], "consulta": []}
    sx_desc = {"horas": "Janela até agora, em horas (padrão 24; no resumo: 1, 6, 24 ou 168)", "de": "Início: AAAA-MM-DD HH:MM (no bruto: HH:MM)",
               "ate": "Fim: AAAA-MM-DD HH:MM (no bruto: HH:MM, até 60 min depois de de)", "sev": "critico, alto, medio, baixo, info (vírgula para vários)",
               "regra": "Parte do nome da regra", "ip": "IP do equipamento", "equipamento": "Nome do equipamento (em eventos: parte do nome; no bruto: hostname exato)",
               "depois_id": "Só eventos com id maior (use o ultimo_id da resposta anterior)", "limite": "Máximo de itens (padrão 500)",
               "dia": "AAAA-MM-DD (padrão hoje)", "q": "Texto contido na linha"}
    for k, (nome, desc, _) in SYSLOG_API_ROTAS.items():
        if k == "consulta":
            paths["/api/x/syslog/consulta"] = {"post": {
                "summary": nome, "description": desc + " Use um token de API (os mesmos do HUB de APIs).", "operationId": "syslog_consulta", "tags": ["Syslog"],
                "security": [{"token": []}],
                "requestBody": {"required": True, "content": {"application/json": {
                    "example": {"de": (agora_sp() - timedelta(hours=1)).strftime("%Y-%m-%d %H:%M"), "ate": agora_sp().strftime("%Y-%m-%d %H:%M"),
                                "sev_min": "info", "limite": 100},
                    "schema": {"type": "object", "properties": {
                    "de": {"type": "string", "description": "Início: AAAA-MM-DD HH:MM[:SS] (padrão: 1 hora atrás)", "example": "2026-12-21 19:00"},
                    "ate": {"type": "string", "description": "Fim: AAAA-MM-DD HH:MM[:SS] (padrão: agora). Período máximo de 7 dias", "example": "2026-12-21 20:00"},
                    "equipamento": {"type": "string", "description": "Parte do hostname ou do nome no Phantom (ex.: rt-escritorio, loja)"},
                    "ip": {"type": "string", "description": "IP de origem exato"},
                    "texto": {"description": "Texto (ou lista de textos, todos obrigatórios) contido na mensagem", "oneOf": [{"type": "string"}, {"type": "array", "items": {"type": "string"}}]},
                    "sev_min": {"type": "string", "description": "Severidade mínima: emerg, alert, crit, err, warn, notice, info, debug (ex.: warn traz warn, err, crit...)"},
                    "sev": {"type": "array", "items": {"type": "string"}, "description": "Só estas severidades"},
                    "limite": {"type": "integer", "description": "Máximo de mensagens devolvidas (padrão 1000, máx. 5000). O resumo conta todas"},
                    "pular": {"type": "integer", "description": "Use o que vier em continuar.pular para pegar a próxima página"},
                    "incluir_linha": {"type": "boolean", "description": "Inclui a linha crua de cada mensagem"},
                    "origem": {"type": "string", "enum": ["phantom", "graylog"], "description": "phantom (padrão): syslog recebido pelo Phantom. graylog: busca no Graylog configurado em Syslog › Configuração; texto aceita a sintaxe de busca do Graylog"}}}}}},
                "responses": {"200": {"description": "{ok, de, ate, quantidade, total_no_periodo, tem_mais, continuar:{de, ate, pular}, resumo:{por_equipamento, por_severidade, codigos_mais_comuns}, eventos_que_afetaram_circuitos, mensagens:[{quando, ip, equipamento, hostname, nome_no_phantom, severidade, codigo, processo, mensagem}]}"},
                              "401": {"description": "Token ausente ou inválido"}, "403": {"description": "API de syslog desligada"},
                              "422": {"description": "Campo inválido"}}}}
            continue
        paths["/api/x/syslog/" + k] = {"get": {"summary": nome, "description": desc + " Use um token de API (os mesmos do HUB de APIs).",
                                                "operationId": "syslog_" + k, "tags": ["Syslog"], "security": [{"token": []}],
                                                "parameters": [{"name": p, "in": "query", "required": k == "bruto" and p in ("de", "ate"),
                                                                "description": sx_desc[p], "schema": {"type": "string"}} for p in sx_par[k]],
                                                "responses": {"200": {"description": "{ok, quantidade, tem_mais, ultimo_id, itens:[...]} (resumo: {ok, kpi, top_regras, top_equipamentos, serie})"},
                                                              "401": {"description": "Token ausente ou inválido"}, "403": {"description": "API de syslog desligada"},
                                                              "422": {"description": "Parâmetro inválido"}}}}
    return {"openapi": "3.1.0", "info": {"title": "Phantom — APIs de consulta", "version": "1.0",
                                         "description": "Rotas customizadas no Phantom (somente comandos show). Autentique em **Authorize** com o token gerado em APIs › Tokens de acesso (cabeçalho `Authorization: Bearer phk_...`)."},
            "servers": [{"url": base}] if base else [],
            "components": {"securitySchemes": {"token": {"type": "http", "scheme": "bearer"}}}, "paths": paths}


async def api_openapi(req):
    if (e := _api_quem_pode_ler(req)):
        return j({"ok": False, "erro": e[0]}, e[1])
    base = f"{req.url.scheme}://{req.headers.get('host', '')}"
    doc = api_openapi_doc(base)
    if req.query_params.get("secao") == "syslog":  # só a API de syslog (para importar numa IA sem as outras rotas)
        doc["paths"] = {k: v for k, v in doc["paths"].items() if k.startswith("/api/x/syslog/")}
        doc["info"] = {"title": "Phantom - API de syslog", "version": doc["info"].get("version", "1.0"),
                       "description": "Leitura do syslog recebido pelo Phantom. Autentique com um token de API (cabeçalho `Authorization: Bearer phk_...`). "
                                      "Para perguntas do tipo 'o que aconteceu das X às Y', use POST /api/x/syslog/consulta."}
    return j(doc)


API_DOCS_HTML = """<!doctype html><html lang="pt-BR"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Phantom — APIs (Swagger)</title><link rel="icon" href="/static/phantom-icone.svg"><link rel="apple-touch-icon" href="/apple-touch-icon.png">
<link rel="stylesheet" href="/static/swagger/swagger-ui.css">
<style>body{margin:0;background:#fafafa}.ph{display:flex;align-items:center;gap:12px;padding:10px 20px;background:#0d1117;color:#e6edf3;font:14px -apple-system,Segoe UI,Roboto,sans-serif}
.ph a{color:#7cb7ff;text-decoration:none}.ph b{font-size:15px}.topbar{display:none}</style></head><body>
<div class="ph"><a href="/#/apis">&larr; Voltar ao Phantom</a><b>APIs do Phantom</b><span style="color:#9aa4b0">Clique em <b>Authorize</b> e cole o token para usar o "Try it out"</span></div>
<div id="swagger"></div><script src="/static/swagger/swagger-ui-bundle.js"></script>
<script>window.ui=SwaggerUIBundle({url:"/api/x/openapi.json",dom_id:"#swagger",deepLinking:true,persistAuthorization:false,
tryItOutEnabled:true,displayRequestDuration:true,defaultModelsExpandDepth:0,docExpansion:"list",requestSnippetsEnabled:true});</script>
</body></html>"""


async def api_docs(req):
    if not usuario_da_sessao(req.cookies.get(COOKIE)):  # a página é para quem está logado; sistemas usam o openapi.json com token
        return Response(status_code=303, headers={"Location": "/#/apis"})
    return Response(API_DOCS_HTML, media_type="text/html; charset=utf-8", headers={"Cache-Control": "no-store"})


async def api_lista_externa(req):
    if (e := _api_quem_pode_ler(req)):
        return j({"ok": False, "erro": e[0]}, e[1])
    with closing(conectar()) as c:
        rotas = [api_rota_dict(r) for r in c.execute("SELECT * FROM api_rotas WHERE ativo=1 ORDER BY slug")]
    return j({"ok": True, "apis": [{"rota": r["caminho"], "metodo": "POST", "nome": r["nome"], "descricao": r["descricao"],
                                    "campos": ["host", *r["variaveis"].keys()], "equipamentos": r["hosts"],
                                    "aceita_outro_ip": r["host_livre"], "comandos": r["comandos"]} for r in rotas]})


# --- gestão pela tela (sessão)
async def apis_listar(req):
    with closing(conectar()) as c:
        rotas = [api_rota_dict(r) for r in c.execute("SELECT * FROM api_rotas ORDER BY nome COLLATE NOCASE")]
    u, p, _ = api_credenciais("cisco_ios")
    return j({"ok": True, "rotas": rotas, "modo": "real", "credencial_ok": bool(u and p),
              "credencial_origem": "API_SSH_USUARIO" if os.environ.get("API_SSH_USUARIO") and os.environ.get("API_SSH_SENHA") else ("SSH_USUARIO" if u and p else ""),
              "fabricantes": {k: v[0] for k, v in API_FAB.items()},
              "tipos": {k: {"label": v[0], "exemplo": v[2]} for k, v in API_TIPOS_VAR.items()},
              "pipes": sorted(API_PIPES_OK), "admin": pode(req, "admin"),
              "aci": {"credencial_ok": all(aci_credenciais()), "tls_verifica": os.environ.get("PHANTOM_ACI_TLS_VERIFICAR", "1").strip().lower() not in ("0", "nao", "não", "false", "off")},
              "f5": {"credencial_ok": bool(os.environ.get("F5_API_USUARIO") and os.environ.get("F5_API_SENHA")) or bool(u and p),
                     "origem": "F5_API_USUARIO" if os.environ.get("F5_API_USUARIO") and os.environ.get("F5_API_SENHA") else "API_SSH_USUARIO"},
              "dwdm": {"credencial_ok": bool(os.environ.get("DWDM_USUARIO") and os.environ.get("DWDM_SENHA")) or bool(u and p),
                       "origem": "DWDM_USUARIO" if os.environ.get("DWDM_USUARIO") and os.environ.get("DWDM_SENHA") else "API_SSH_USUARIO"},
              "aruba": {"auto": ARUBA_AUTO, "conductor": os.environ.get("ARUBA_MC_HOST", ""),
                        "credencial_ok": bool(os.environ.get("ARUBA_USERNAME") and os.environ.get("ARUBA_PASSWORD")) or bool(u and p)}})


async def apis_chamadas(req):
    """Tela APIs › Chamadas: todas as chamadas do período (auditoria 'chamou API') + números para os gráficos."""
    q = req.query_params
    try:
        dias = int(q.get("dias") or 7)
    except ValueError:
        dias = 7
    dias = dias if dias in (1, 7, 30) else 7
    f_rota, f_res, f_quem = (q.get("rota") or "").strip(), (q.get("res") or "").strip(), (q.get("quem") or "").strip()
    agora_dt = datetime.now(FUSO)
    if dias == 1:
        ini = agora_dt.replace(hour=0, minute=0, second=0, microsecond=0)
        rotulos, corte = [(ini + timedelta(hours=h)).strftime("%Y-%m-%d %H") for h in range(24)], 13
    else:
        ini = (agora_dt - timedelta(days=dias - 1)).replace(hour=0, minute=0, second=0, microsecond=0)
        rotulos, corte = [(ini + timedelta(days=d)).strftime("%Y-%m-%d") for d in range(dias)], 10
    idx = {r: i for i, r in enumerate(rotulos)}
    with closing(conectar()) as c:
        rows = [dict(r) for r in c.execute(
            "SELECT id, quando, usuario, origem, ip, alvo, detalhe, resultado FROM auditoria "
            "WHERE categoria='api' AND acao='chamou API' AND quando>=? ORDER BY quando DESC, id DESC", (ini.strftime("%Y-%m-%d %H:%M:%S"),))]
        nomes = {"/api/x/" + r["slug"]: r["nome"] for r in c.execute("SELECT slug, nome FROM api_rotas")}
    todas_rotas, todos_quem = sorted({r["alvo"] or "?" for r in rows}), sorted({r["usuario"] or "?" for r in rows})
    lista, ok_s, err_s, c_rota, c_quem, c_host, t_rota = [], [0] * len(rotulos), [0] * len(rotulos), {}, {}, {}, {}
    durs, n_err = [], 0
    for r in rows:
        if (f_rota and r["alvo"] != f_rota) or (f_quem and r["usuario"] != f_quem) or (f_res == "ok" and r["resultado"] != "ok") or (f_res == "erro" and r["resultado"] == "ok"):
            continue
        try:
            d = json.loads(r["detalhe"] or "{}")
            d = d if isinstance(d, dict) else {}
        except ValueError:
            d = {}
        dur = d.get("duracao_ms") if isinstance(d.get("duracao_ms"), (int, float)) else None
        hosts = d.get("hosts") if isinstance(d.get("hosts"), list) else []
        rota, quem, ok = r["alvo"] or "?", r["usuario"] or "?", r["resultado"] == "ok"
        n_err += 0 if ok else 1
        i = idx.get((r["quando"] or "")[:corte])
        if i is not None:
            (ok_s if ok else err_s)[i] += 1
        c_rota[rota] = c_rota.get(rota, 0) + 1
        c_quem[quem] = c_quem.get(quem, 0) + 1
        for h in hosts:
            c_host[str(h)] = c_host.get(str(h), 0) + 1
        if dur is not None:
            durs.append(dur)
            t_rota.setdefault(rota, []).append(dur)
        if len(lista) < 1000:
            lista.append({"id": r["id"], "quando": r["quando"], "rota": rota, "nome": nomes.get(rota, ""), "quem": quem, "origem": r["origem"] or "",
                          "ip": r["ip"] or "", "ok": ok, "duracao_ms": dur, "hosts": hosts, "comandos": d.get("comandos"),
                          "com_erro": d.get("com_erro") or [], "erros": d.get("erros") or {}})
    top = lambda cont, n=8: [{"nome": k, "n": v} for k, v in sorted(cont.items(), key=lambda x: -x[1])[:n]]
    total = sum(c_rota.values())
    durs.sort()
    return j({"ok": True, "dias": dias, "gerado": agora(), "rotulos": rotulos, "rotas": todas_rotas, "quem": todos_quem,
              "resumo": {"total": total, "falhas": n_err, "ok": total - n_err,
                         "tempo_medio_ms": int(sum(durs) / len(durs)) if durs else None,
                         "p95_ms": durs[min(len(durs) - 1, int(len(durs) * .95))] if durs else None,
                         "apis": len(c_rota), "quem": len(c_quem), "equipamentos": len(c_host)},
              "serie_ok": ok_s, "serie_erro": err_s, "top_rotas": top(c_rota), "top_quem": top(c_quem), "top_hosts": top(c_host),
              "tempo_rotas": sorted(({"nome": k, "n": int(sum(v) / len(v)), "chamadas": len(v)} for k, v in t_rota.items()), key=lambda x: -x["n"])[:8],
              "lista": lista, "cortada": total > len(lista)})


async def apis_criar(req):
    if (e := so_admin(req)):
        return erro(e, 403)
    err, campos = api_validar_rota(await corpo(req))
    if err:
        return erro(err)
    campos["criado"] = campos["alterado"] = agora()
    with _db_lock, closing(conectar()) as c, c:
        cur = c.execute(f"INSERT INTO api_rotas({','.join(campos)}) VALUES({','.join('?' * len(campos))})", list(campos.values()))
        nid = cur.lastrowid
    auditar(req, "api", "criou API", f"/api/x/{campos['slug']}", {"comandos": json.loads(campos["comandos"])})
    return j({"ok": True, "id": nid})


async def apis_alterar(req):
    if (e := so_admin(req)):
        return erro(e, 403)
    rid = req.path_params["id"]
    with closing(conectar()) as c:
        antes = c.execute("SELECT * FROM api_rotas WHERE id=?", (rid,)).fetchone()
    if not antes:
        return erro("API não encontrada.", 404)
    err, campos = api_validar_rota(await corpo(req), rid)
    if err:
        return erro(err)
    campos["alterado"] = agora()
    with _db_lock, closing(conectar()) as c, c:
        c.execute(f"UPDATE api_rotas SET {','.join(k + '=?' for k in campos)} WHERE id=?", [*campos.values(), rid])
    auditar(req, "api", "alterou API", f"/api/x/{campos['slug']}", diferencas(dict(antes), campos))
    return j({"ok": True})


async def apis_ativar(req):
    """Chavinha do card: liga/desliga a API. Desligada some do Swagger/openapi.json e da lista, e a chamada dá 404."""
    if (e := so_admin(req)):
        return erro(e, 403)
    d = await corpo(req)
    ativo = 1 if d.get("ativo") else 0
    rid = req.path_params["id"]
    with _db_lock, closing(conectar()) as c, c:
        r = c.execute("SELECT slug FROM api_rotas WHERE id=?", (rid,)).fetchone()
        if not r:
            return erro("API não encontrada.", 404)
        c.execute("UPDATE api_rotas SET ativo=?, alterado=? WHERE id=?", (ativo, agora(), rid))
    auditar(req, "api", "ativou API" if ativo else "desativou API", f"/api/x/{r['slug']}")
    return j({"ok": True, "ativo": bool(ativo)})


async def apis_apagar(req):
    if (e := so_admin(req)):
        return erro(e, 403)
    rid = req.path_params["id"]
    with _db_lock, closing(conectar()) as c, c:
        r = c.execute("SELECT slug FROM api_rotas WHERE id=?", (rid,)).fetchone()
        if not r:
            return erro("API não encontrada.", 404)
        c.execute("DELETE FROM api_rotas WHERE id=?", (rid,))
    auditar(req, "api", "apagou API", f"/api/x/{r['slug']}")
    return j({"ok": True})


async def apis_testar(req):
    if (e := exigir_operador(req)):
        return erro(e, 403)
    with closing(conectar()) as c:
        r = c.execute("SELECT * FROM api_rotas WHERE id=?", (req.path_params["id"],)).fetchone()
    if not r:
        return erro("API não encontrada.", 404)
    u = req.state.usuario
    st, corpo_r = await api_rodar(api_rota_dict(r), await corpo(req), req, u["usuario"], u.get("origem", "local"))
    return j(corpo_r, st)


def _tok_pub(t):
    return {k: t.get(k) for k in ("id", "nome", "prefixo", "criado", "criado_por", "ultimo_uso", "ultimo_ip", "usos", "ativo", "logs", "syslog")}


# ---------------------------------------------------------------- Logs API: 6 rotas fixas de logs para ferramentas externas (IA, SIEM...)
LOGS_API_CATEG = ["acesso", "circuitos", "usuarios", "autenticacao", "backup", "integracoes", "certificado", "seguranca", "api", "f5"]
_VERBOS_MUDANCA = ("alterou", "criou", "apagou", "editou", "ativou", "revogou", "cadastrou", "restaurou", "adicionou", "removeu",
                   "importou", "ligou", "desligou", "liberou", "tirou", "resetou", "confiou", "trocou")
LOGS_ROTAS = {  # slug -> (nome, descrição, comutação?, filtro SQL da auditoria ou None = tudo, dias ou None)
    "todos": ("Todos os logs", "Tudo o que o Phantom registrou: sistema e comutações.", True, None, None),
    "30-dias": ("Últimos 30 dias", "Todos os logs dos últimos 30 dias.", True, None, 30),
    "7-dias": ("Últimos 7 dias", "Todos os logs dos últimos 7 dias.", True, None, 7),
    "seguranca": ("Segurança", "Logins, senha errada, MFA, bloqueios, Danger Zone, tokens recusados e certificado.", False,
                  ("(categoria IN ('acesso','autenticacao','seguranca','certificado') OR acao IN "
                   "('token inválido recusado','Logs API recusada (token sem permissão)','login no F5 recusado'))", []), None),
    "alteracoes": ("Alterações", "O que mudou na rede: comutações dos circuitos e mudanças aplicadas e sincronizadas no F5.", True,
                   ("(categoria='f5' AND acao IN ('aplicou mudança F5','sincronizou F5','sync F5 falhou'))", []), None),
    "alteracoes-sistema": ("Alterações do sistema", "O que mudou no Phantom: usuários, APIs, tokens, circuitos, BIG-IPs, backup, integrações e políticas.", False,
                           ("((" + " OR ".join("acao LIKE ?" for _ in _VERBOS_MUDANCA) + ") AND acao NOT LIKE '%mudança F5%' AND acao <> 'trocou o autenticador (MFA)')",
                            [v + " %" for v in _VERBOS_MUDANCA]), None),
}
LOGS_MAX = 5000


def logs_rota_consultar(slug, limite=None):
    nome, _, com_comut, filtro, dias = LOGS_ROTAS[slug]
    limite = max(1, min(int(limite or LOGS_MAX), LOGS_MAX))
    desde = (datetime.now(FUSO) - timedelta(days=dias - 1)).strftime("%Y-%m-%d 00:00:00") if dias else None
    itens = []
    with closing(conectar()) as c:
        w, a = [], []
        if desde: w.append("quando>=?"); a.append(desde)
        if filtro: w.append(filtro[0]); a += filtro[1]
        for r in c.execute("SELECT * FROM auditoria" + (" WHERE " + " AND ".join(w) if w else "") + " ORDER BY id DESC LIMIT ?", a + [limite + 1]):
            r = dict(r)
            try:
                det = json.loads(r.get("detalhe") or "null")
            except ValueError:
                det = r.get("detalhe")
            itens.append({"tipo": "sistema", "id": r["id"], "quando": r["quando"], "categoria": r.get("categoria"), "acao": r.get("acao"),
                          "usuario": r.get("usuario"), "origem": r.get("origem"), "ip": r.get("ip"), "alvo": r.get("alvo"),
                          "resultado": r.get("resultado"), "detalhe": det})
        if com_comut:
            for r in c.execute("SELECT * FROM historico" + (" WHERE quando>=?" if desde else "") + " ORDER BY id DESC LIMIT ?", ([desde] if desde else []) + [limite + 1]):
                r = dict(r)
                itens.append({"tipo": "comutacao", "id": r["id"], "quando": r["quando"], "categoria": "circuitos",
                              "acao": "desligou" if r.get("acao") == "desligar" else "religou" if r.get("acao") == "religar" else r.get("acao"),
                              "usuario": r.get("usuario"), "usuario_rede": r.get("rede_usuario"), "circuito": r.get("circuito"),
                              "grupo": r.get("grupo"), "motivo": r.get("motivo"), "resultado": r.get("resultado")})
    itens.sort(key=lambda x: (x["quando"] or "", x["id"]), reverse=True)
    mais = len(itens) > limite
    return {"ok": True, "rota": slug, "nome": nome, "gerado": agora(), "desde": desde, "quantidade": min(len(itens), limite),
            "tem_mais": mais, "itens": itens[:limite]}


async def logs_api(req):
    """GET /api/x/logs/<rota>: token com permissão de logs (ou admin logado, para o Testar da tela)."""
    slug = req.path_params.get("rota", "")
    if slug not in LOGS_ROTAS:
        return j({"ok": False, "erro": "Rota de logs não existe. Use: " + ", ".join("/api/x/logs/" + k for k in LOGS_ROTAS)}, 404)
    u = usuario_da_sessao(req.cookies.get(COOKIE))
    if u and u.get("perfil") == "admin":
        quem = None
    else:
        t, err, st = api_token_valido(req)
        if not t:
            return j({"ok": False, "erro": err}, st)
        if not t.get("logs"):
            auditar(req, "api", "Logs API recusada (token sem permissão)", t["nome"], resultado="falhou", usuario=t["nome"], origem="token", sev="aviso")
            return j({"ok": False, "erro": "Este token não tem permissão para ler os logs. Libere em Administração › Logs API."}, 403)
        if cfg().get("logs_api_ativo", "1") != "1":
            return j({"ok": False, "erro": "A Logs API está desligada em Administração › Logs API."}, 403)
        quem = t["nome"]
    try:
        r = logs_rota_consultar(slug, req.query_params.get("limite"))
    except ValueError:
        return j({"ok": False, "erro": "limite deve ser um número."}, 422)
    if quem:  # cada leitura feita por token fica registrada
        auditar(req, "api", "leu logs pela Logs API", f"/api/x/logs/{slug} · {r['quantidade']} registro(s)", usuario=quem, origem="token")
    return j(r)

async def logs_api_config(req):
    if (e := so_admin(req)):
        return erro(e, 403)
    if req.method == "POST":
        d = await corpo(req)
        if (m := await checar_senha(req, d.get("senha", ""))):
            return erro(m, 403)
        if "ativo" in d:
            cfg_salvar({"logs_api_ativo": "1" if d["ativo"] else "0"})
            auditar(req, "api", ("ligou" if d["ativo"] else "desligou") + " a Logs API", "")
        if "token_id" in d:
            with _db_lock, closing(conectar()) as c, c:
                t = c.execute("SELECT nome FROM api_tokens WHERE id=? AND ativo=1", (d["token_id"],)).fetchone()
                if not t:
                    return erro("Token não encontrado.", 404)
                c.execute("UPDATE api_tokens SET logs=? WHERE id=?", (1 if d.get("logs") else 0, d["token_id"]))
            auditar(req, "api", ("liberou" if d.get("logs") else "tirou") + " acesso aos logs do token", t["nome"], sev="aviso")
    with closing(conectar()) as c:
        ts = [_tok_pub(dict(t)) for t in c.execute("SELECT * FROM api_tokens WHERE ativo=1 ORDER BY id DESC")]
    rotas = [{"slug": k, "caminho": "/api/x/logs/" + k, "nome": v[0], "descricao": v[1]} for k, v in LOGS_ROTAS.items()]
    return j({"ok": True, "ativo": cfg().get("logs_api_ativo", "1") == "1", "tokens": ts, "rotas": rotas})


async def apis_tokens(req):
    if (e := so_admin(req)):
        return erro(e, 403)
    with closing(conectar()) as c:
        ts = [_tok_pub(dict(t)) for t in c.execute("SELECT * FROM api_tokens WHERE ativo=1 ORDER BY id DESC")]
    return j({"ok": True, "tokens": ts})


async def apis_token_criar(req):
    if (e := so_admin(req)):
        return erro(e, 403)
    d = await corpo(req)
    if (m := await checar_senha(req, d.get("senha", ""))):
        return erro(m, 403)
    nome = str(d.get("nome") or "").strip()[:60]
    if not nome:
        return erro("Dê um nome para o token (ex.: IA interna, Zabbix).")
    tok = "phk_" + secrets.token_urlsafe(32)
    with _db_lock, closing(conectar()) as c, c:
        if c.execute("SELECT 1 FROM api_tokens WHERE nome=? AND ativo=1", (nome,)).fetchone():
            return erro("Já existe um token ativo com esse nome.")
        c.execute("INSERT INTO api_tokens(nome, token_hash, prefixo, criado, criado_por, usos, ativo) VALUES(?,?,?,?,?,0,1)",
                  (nome, tok_hash(tok), tok[:10], agora(), req.state.usuario["usuario"]))
    auditar(req, "api", "criou token de API", nome)
    return j({"ok": True, "token": tok})


async def apis_token_revogar(req):
    if (e := so_admin(req)):
        return erro(e, 403)
    d = await corpo(req)
    if (m := await checar_senha(req, d.get("senha", "") or req.headers.get("x-phantom-senha", ""))):
        return erro(m, 403)
    with _db_lock, closing(conectar()) as c, c:
        t = c.execute("SELECT nome FROM api_tokens WHERE id=? AND ativo=1", (req.path_params["id"],)).fetchone()
        if not t:
            return erro("Token não encontrado.", 404)
        c.execute("UPDATE api_tokens SET ativo=0 WHERE id=?", (req.path_params["id"],))
    auditar(req, "api", "revogou token de API", t["nome"])
    return j({"ok": True})


# ---------------------------------------------------------------- dashboard (Home)
def _dash_dados(dias, adm):
    """Números da Home. dias: 1 (hoje, por hora), 7 ou 30 (por dia). Segurança/saúde só para admin."""
    agora_dt = datetime.now(FUSO)
    if dias == 1:
        ini = agora_dt.replace(hour=0, minute=0, second=0, microsecond=0)
        rotulos = [(ini + timedelta(hours=h)).strftime("%Y-%m-%d %H") for h in range(24)]
        corte = 13
    else:
        ini = (agora_dt - timedelta(days=dias - 1)).replace(hour=0, minute=0, second=0, microsecond=0)
        rotulos = [(ini + timedelta(days=d)).strftime("%Y-%m-%d") for d in range(dias)]
        corte = 10
    ini_s = ini.strftime("%Y-%m-%d %H:%M:%S")
    idx = {r: i for i, r in enumerate(rotulos)}

    def serie(linhas):  # linhas: iterável de 'quando' → contagem por balde
        v = [0] * len(rotulos)
        for q in linhas:
            i = idx.get((q or "")[:corte])
            if i is not None:
                v[i] += 1
        return v

    def top(cont, n=5):
        return [{"nome": k, "n": v} for k, v in sorted(cont.items(), key=lambda x: -x[1])[:n]]

    out = {"ok": True, "dias": dias, "gerado": agora(), "rotulos": rotulos, "admin": adm}
    with closing(conectar()) as c:
        # links
        circs = [dict(r) for r in c.execute("SELECT c.*, g.nome AS gnome, g.modo AS gmodo FROM circuitos c LEFT JOIN grupos g ON g.id=c.grupo_id")]
        grupos = {}
        for x in circs:
            grupos.setdefault(x["grupo_id"], {"nome": x["gnome"], "modo": x["gmodo"], "c": []})["c"].append(x)
        em_backup, fora = [], []
        for g in grupos.values():
            lig = [x for x in g["c"] if x["ligado"]]
            if not lig:
                fora.append(g["nome"])
            elif g["modo"] != "ativo-ativo" and any(x["papel"] == "ativo" for x in g["c"]) and not any(x["papel"] == "ativo" for x in lig):
                em_backup.append(g["nome"])
        op, tp = {}, {}
        for x in circs:
            op[(x.get("operadora") or "").strip() or "—"] = op.get((x.get("operadora") or "").strip() or "—", 0) + 1
            tp[(x.get("tipo") or "").strip() or "—"] = tp.get((x.get("tipo") or "").strip() or "—", 0) + 1
        out["links"] = {"total": len(circs), "grupos": len(grupos),
                        "ativos": sum(1 for x in circs if x["ligado"] and x["papel"] == "ativo"),
                        "standby": sum(1 for x in circs if x["ligado"] and x["papel"] == "standby"),
                        "desligados": sum(1 for x in circs if not x["ligado"]),
                        "em_backup": em_backup, "fora": fora, "operadoras": top(op, 6), "tipos": top(tp, 6)}
        # comutações
        h = [dict(r) for r in c.execute("SELECT quando, usuario, circuito, grupo, acao, resultado FROM historico WHERE quando>=?", (ini_s,))]
        cc, cu = {}, {}
        for x in h:
            k = f"{x['circuito']} · {x['grupo']}"
            cc[k] = cc.get(k, 0) + 1
            cu[x["usuario"] or "?"] = cu.get(x["usuario"] or "?", 0) + 1
        out["comutacoes"] = {"total": len(h), "falhas": sum(1 for x in h if x["resultado"] != "ok"),
                             "desligar": sum(1 for x in h if x["acao"] == "desligar"), "religar": sum(1 for x in h if x["acao"] == "religar"),
                             "serie": serie(x["quando"] for x in h), "top_circuitos": top(cc), "top_usuarios": top(cu)}
        # APIs
        a = [dict(r) for r in c.execute("SELECT quando, alvo, detalhe, resultado, usuario FROM auditoria WHERE categoria='api' AND acao='chamou API' AND quando>=?", (ini_s,))]
        ca, durs = {}, []
        for x in a:
            ca[x["alvo"] or "?"] = ca.get(x["alvo"] or "?", 0) + 1
            try:
                d = json.loads(x["detalhe"] or "{}")
                if isinstance(d.get("duracao_ms"), (int, float)):
                    durs.append(d["duracao_ms"])
            except (ValueError, TypeError):
                pass
        rot = c.execute("SELECT COUNT(*) AS t, SUM(ativo) AS a FROM api_rotas").fetchone()
        tok = c.execute("SELECT COUNT(*) AS t FROM api_tokens WHERE ativo=1").fetchone()
        out["apis"] = {"chamadas": len(a), "falhas": sum(1 for x in a if x["resultado"] != "ok"),
                       "tempo_medio_ms": int(sum(durs) / len(durs)) if durs else None,
                       "serie": serie(x["quando"] for x in a), "top": top(ca),
                       "rotas": rot["t"] or 0, "rotas_ativas": rot["a"] or 0, "tokens": tok["t"] or 0}
        # F5
        f5d = [dict(r) for r in c.execute("SELECT id, nome FROM f5_devices")]
        papeis = {"active": 0, "standby": 0, "standalone": 0, "sem_status": 0}
        lidos = [(_f5_status.get(d["id"]) or {}).get("lido") for d in f5d]
        lidos = [x for x in lidos if x]
        for d in f5d:
            st = _f5_status.get(d["id"]) or {}
            fo = st.get("failover") or ""
            papeis["standby" if fo == "STANDBY" else ("active" if st.get("ha_par") else "standalone") if fo == "ACTIVE" else "sem_status"] += 1
        fm = [dict(r) for r in c.execute("SELECT status, aplicado, resultado FROM f5_mudancas")]
        aplic = [x for x in fm if x["status"] == "aplicada" and (x["aplicado"] or "") >= ini_s]
        falhas_f5 = 0
        for x in fm:
            try:
                r = json.loads(x["resultado"]) if x["resultado"] else None
            except ValueError:
                r = None
            if x["status"] != "aplicada" and r and not r.get("ok") and (x["aplicado"] or "") >= ini_s:
                falhas_f5 += 1
        out["f5"] = {"devices": len(f5d), **papeis, "lido": min(lidos) if lidos else None, "aplicadas": len(aplic), "falhas": falhas_f5,
                     "rascunhos": sum(1 for x in fm if x["status"] == "rascunho"), "serie": serie(x["aplicado"] for x in aplic)}
        # acesso
        ok_login = [dict(r) for r in c.execute("SELECT quando, usuario FROM auditoria WHERE categoria='acesso' AND acao='entrou' AND quando>=?", (ini_s,))]
        sess = [dict(r) for r in c.execute("SELECT usuario, origem, ultimo, criada, ip FROM sessoes WHERE expira>?", (time.time(),))]
        inat = politica("sessao_inatividade")
        vivas = [x for x in sess if not inat or time.time() - (x["ultimo"] or x["criada"]) <= inat * 60]
        out["acesso"] = {"logins": len(ok_login), "usuarios_distintos": len({x["usuario"] for x in ok_login}),
                         "online": len({x["usuario"].lower() for x in vivas}), "sessoes": len(vivas),
                         "usuarios": c.execute("SELECT COUNT(*) FROM usuarios WHERE ativo=1").fetchone()[0]}
        if adm:
            out["acesso"]["online_lista"] = sorted({x["usuario"] for x in vivas}, key=str.lower)[:12]
            seg = [dict(r) for r in c.execute(
                "SELECT quando, usuario, ip, categoria, acao, alvo FROM auditoria WHERE quando>=? AND ("
                "(categoria='acesso' AND (acao LIKE 'login falhou%' OR acao LIKE 'login recusado%' OR acao LIKE 'login bloqueado%' OR acao LIKE 'acesso bloqueado%')) "
                "OR (categoria='api' AND acao='token inválido recusado') OR (categoria='seguranca' AND (acao LIKE 'falhou%' OR acao LIKE 'comutação barrada%' OR acao LIKE 'tentou%')) "
                "OR (categoria='f5' AND acao='login no F5 recusado')) ORDER BY id DESC", (ini_s,))]
            falhas = [x for x in seg if x["categoria"] == "acesso" and (x["acao"].startswith("login falhou") or x["acao"].startswith("login recusado"))]
            fu, fi = {}, {}
            for x in falhas:
                u = (x["alvo"] or x["usuario"] or "?").strip() or "?"
                fu[u] = fu.get(u, 0) + 1
                fi[x["ip"] or "?"] = fi.get(x["ip"] or "?", 0) + 1
            out["seguranca"] = {
                "login_falhas": len(falhas),
                "login_bloqueios": sum(1 for x in seg if x["acao"].startswith("login bloqueado")),
                "ip_bloqueado": sum(1 for x in seg if x["acao"].startswith("acesso bloqueado")),
                "token_invalido": sum(1 for x in seg if x["acao"] == "token inválido recusado"),
                "danger_falhas": sum(1 for x in seg if x["categoria"] == "seguranca" and "Danger Zone" in x["acao"]),
                "cmd_barrado": sum(1 for x in seg if x["categoria"] == "seguranca" and ("barrada" in x["acao"] or x["acao"].startswith("tentou"))),
                "f5_login_recusado": sum(1 for x in seg if x["categoria"] == "f5"),
                "serie": serie(x["quando"] for x in falhas), "top_usuarios": top(fu), "top_ips": top(fi),
                "ultimos": [{"quando": x["quando"], "acao": x["acao"], "usuario": x["usuario"], "alvo": x["alvo"], "ip": x["ip"]} for x in seg[:8]]}
    if adm:
        k = cfg()
        bk = sorted(BACKUP_DIR.glob("*.json"), key=lambda p: p.stat().st_mtime, reverse=True)
        try:
            sftp_u = json.loads(k.get("sftp_ultimo") or "{}")
        except ValueError:
            sftp_u = {}
        tls, _ = tls_atual()
        out["saude"] = {
            "backup": {"quando": datetime.fromtimestamp(bk[0].stat().st_mtime, FUSO).strftime("%Y-%m-%d %H:%M:%S"), "arquivos": len(bk)} if bk else None,
            "sftp": {"ativo": k.get("sftp_ativo") == "1", "ultimo": sftp_u},
            "syslog": {"ativo": k.get("syslog_ativo") == "1", "host": k.get("syslog_host") or ""},
            "tacacs": tacacs_ligado(k), "acl": k.get("acl_ativo") == "1",
            "https": {"dias": tls["dias"], "fim": tls["fim"], "autoassinado": tls["autoassinado"]} if tls else None,
            "banco_mb": round(DB.stat().st_size / 1048576, 1) if DB.exists() else 0,
        }
    out["bgp"] = cache_curto(("homebgp", dias), 60, lambda: _dash_bgp(ini))
    try:
        out["cloud"] = cloud_resumo()
    except Exception:  # noqa: BLE001  (o card de nuvens nunca derruba a Home)
        out["cloud"] = None
    try:
        rows, limite = dom_linhas()
        av = sorted((r for r in rows if r["a_vencer"]), key=lambda r: r["dias"])
        out["dominios"] = {"total": len(rows), "a_vencer": len(av), "alerta_dias": limite,
                           "lista": [{"dominio": r["dominio"], "dias": r["dias"]} for r in av[:12]]} if rows else None
    except Exception:  # noqa: BLE001  (o card de domínios nunca derruba a Home)
        out["dominios"] = None
    try:
        out["rotas"] = lg_resumo_home()
    except Exception:  # noqa: BLE001  (o card de rotas nunca derruba a Home)
        out["rotas"] = None
    return out


def _dash_bgp(ini):
    """Sessões BGP do dashboard de syslog, no mesmo período da Home."""
    c = syslog_db()
    if not c:
        return None
    try:
        nomes = {x["ip"]: x["equipamento"] for x in _syslog_circuitos() if x["equipamento"]}
        with closing(c):
            return sys_bgp(c, ini.replace(tzinfo=None), agora_sp() + timedelta(minutes=1), nomes, _syslog_circuitos())
    except sqlite3.Error:
        return None


def _atividade(dias, limite=300):
    """Linha do tempo do que mudou no ambiente: comutações de link, mudanças aplicadas no F5 e registros DNS."""
    agora_dt = datetime.now(FUSO)
    ini = agora_dt.replace(hour=0, minute=0, second=0, microsecond=0) - timedelta(days=dias - 1)
    ini_s = ini.strftime("%Y-%m-%d %H:%M:%S")
    itens = []
    with closing(conectar()) as c:
        for r in c.execute("SELECT id, quando, usuario, circuito, grupo, acao, motivo, resultado FROM historico "
                           "WHERE quando >= ? AND COALESCE(simulado, 0) = 0 ORDER BY quando DESC LIMIT ?", (ini_s, limite)):
            ok = r["resultado"] == "ok"
            verbo = {"desligar": "desligou", "religar": "religou"}.get(r["acao"], r["acao"] or "")
            if not ok:
                verbo = f"falhou ao {r['acao']}" if r["acao"] in ("desligar", "religar") else "falhou"
            itens.append({"quando": r["quando"], "modulo": "link", "acao": verbo, "alvo": r["circuito"] or "",
                          "contexto": r["grupo"] or "", "detalhe": "", "ticket": r["motivo"] or "", "usuario": r["usuario"] or "", "ok": ok})
        for r in c.execute("SELECT quando, usuario, categoria, acao, alvo, detalhe, resultado FROM auditoria WHERE quando >= ? AND ("
                           "(categoria='f5' AND (acao='aplicou mudança F5' OR acao LIKE 'mudança F5 falhou%')) OR "
                           "(categoria='dns' AND acao LIKE '% registro DNS')) ORDER BY quando DESC LIMIT ?", (ini_s, limite * 2)):
            try:
                d = json.loads(r["detalhe"] or "{}")
            except ValueError:
                d = {}
            ok = r["resultado"] == "ok"
            if r["categoria"] == "f5":
                objs = d.get("objetos") or []
                det = ", ".join(str(x) for x in objs[:3]) + (f" e mais {len(objs) - 3}" if len(objs) > 3 else "")
                itens.append({"quando": r["quando"], "modulo": "f5", "acao": "aplicou mudança" if ok else "mudança falhou (nada aplicado)",
                              "alvo": r["alvo"] or "", "contexto": d.get("device", ""), "detalhe": det, "ticket": "",
                              "usuario": r["usuario"] or "", "ok": ok})
            else:
                verbo = (r["acao"] or "").split(" ")[0]
                antes, depois, tipo = d.get("antes", ""), d.get("depois", ""), d.get("tipo", "")
                det = f"{tipo} {antes} → {depois}" if antes and depois else f"{tipo} {depois or antes}".strip()
                if not ok:
                    verbo = {"criou": "falhou ao criar", "alterou": "falhou ao alterar", "removeu": "falhou ao remover"}.get(verbo, "falhou")
                itens.append({"quando": r["quando"], "modulo": "dns", "acao": verbo, "alvo": r["alvo"] or "", "contexto": d.get("zona", ""),
                              "detalhe": det, "ticket": d.get("ticket", ""), "usuario": r["usuario"] or "", "ok": ok})
    itens.sort(key=lambda x: x["quando"], reverse=True)
    itens = itens[:limite]
    cont = {"link": 0, "f5": 0, "dns": 0, "falhas": 0}
    for x in itens:
        cont[x["modulo"]] += 1
        cont["falhas"] += 0 if x["ok"] else 1
    return {"ok": True, "dias": dias, "itens": itens, "contadores": cont, "gerado": agora_dt.strftime("%Y-%m-%d %H:%M:%S")}


async def atividade(req):
    try:
        dias = int(req.query_params.get("dias") or 1)
    except ValueError:
        dias = 1
    dias = dias if dias in (1, 7, 30) else 1
    return j(await run_in_threadpool(_atividade, dias))


async def dashboard(req):
    try:
        dias = int(req.query_params.get("dias") or 7)
    except ValueError:
        dias = 7
    dias = dias if dias in (1, 7, 30) else 7
    return j(await run_in_threadpool(_dash_dados, dias, pode(req, "admin")))


# ---------------------------------------------------------------- Módulo F5 (BIG-IP)
# Tudo pela API REST do BIG-IP (iControl REST), sem f5-sdk:
#   login por token (/mgmt/shared/authn/login), listas lidas do F5, pré-checagem só leitura,
#   aplicação numa TRANSAÇÃO (tudo ou nada) e config-sync to-group.
# Credencial: quem aplica usa o PRÓPRIO usuário/senha do F5. A senha não é guardada: o Phantom
# guarda só o token do F5 em memória, por sessão do Phantom e por equipamento, até expirar.
# Opcional no .env: F5_API_USUARIO / F5_API_SENHA = conta SÓ DE LEITURA, para o status e as listas sem pedir senha.
# TLS: PHANTOM_F5_TLS_VERIFICAR=0 desliga a checagem do certificado de gerência (padrão: verifica);
#      PHANTOM_F5_CA=/caminho/ca.pem usa uma CA própria.
import urllib.request  # noqa: E402
import urllib.error  # noqa: E402
import unicodedata  # noqa: E402

F5_TIMEOUT = 30
F5_NOME_RE = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_.:\-]{0,199}")
F5_PART_RE = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_\-]{0,63}")
F5_LB = ["round-robin", "least-connections-member", "least-connections-node", "ratio-member", "ratio-node",
         "fastest-node", "observed-member", "predictive-member", "dynamic-ratio-member", "least-sessions"]
F5_MONITOR_TIPOS = ["tcp-half-open", "tcp", "http", "https", "gateway-icmp", "icmp", "udp", "tcp-echo"]
F5_GRUPOS_FORA = {"device_trust_group", "gtm", "dos-global-dg"}  # não aparecem no Sync
F5_TIPOS = {
    "vip_pool": "VIP + Pool + Nodes", "gtm": "GTM Pool + Wide IP", "vip": "Virtual Server (VIP)", "pool": "Pool",
    "membros": "Adicionar nodes a um pool", "node": "Node", "address_list": "Address List (AFM)",
}
_f5_tokens = {}       # (chave da sessão, device_id) -> {"token", "exp", "usuario"}
_f5_status = {}       # device_id -> último status lido
_f5_lock = threading.Lock()


def f5_desc(txt):
    """Limpa a descrição: sem acento, sem aspas/barra, só [A-Za-z0-9 espaço - _ , .]."""
    s = unicodedata.normalize("NFKD", str(txt or "").strip())
    s = "".join(ch for ch in s if not unicodedata.combining(ch))
    s = s.replace("–", "-").replace("—", "-").replace('"', "").replace("\\", "")
    return re.sub(r"[^a-zA-Z0-9\s\-_,.]", "", s)[:255]


def f5_ssl_ctx():
    if os.environ.get("PHANTOM_F5_TLS_VERIFICAR", "1").strip().lower() in ("0", "nao", "não", "false", "off"):
        ctx = ssl.create_default_context()
        ctx.check_hostname = False
        ctx.verify_mode = ssl.CERT_NONE
        return ctx
    ca = os.environ.get("PHANTOM_F5_CA", "").strip()
    return ssl.create_default_context(cafile=ca) if ca else ssl.create_default_context()


class F5Erro(Exception):
    def __init__(self, msg, status=0):
        super().__init__(msg)
        self.status = status


def f5_req(host, metodo, caminho, corpo_=None, token=None, extra=None, timeout=F5_TIMEOUT):
    url = f"https://{host}{caminho}"
    h = {"Content-Type": "application/json", "Accept": "application/json"}
    if token:
        h["X-F5-Auth-Token"] = token
    h.update(extra or {})
    dados = json.dumps(corpo_).encode() if corpo_ is not None else None
    r = urllib.request.Request(url, data=dados, headers=h, method=metodo)
    try:
        with urllib.request.urlopen(r, timeout=timeout, context=f5_ssl_ctx()) as resp:
            txt = resp.read().decode("utf-8", "replace")
            return json.loads(txt) if txt.strip() else {}
    except urllib.error.HTTPError as ex:
        txt = ex.read().decode("utf-8", "replace")
        try:
            msg = json.loads(txt).get("message") or txt
        except Exception:
            msg = txt or str(ex)
        raise F5Erro(str(msg)[:600], ex.code)
    except ssl.SSLCertVerificationError as ex:
        raise F5Erro(f"Certificado do F5 não é confiável ({ex.verify_message}). Use PHANTOM_F5_CA com a CA da empresa "
                     "ou, em último caso, PHANTOM_F5_TLS_VERIFICAR=0 no .env.")
    except (urllib.error.URLError, socket.timeout, OSError) as ex:
        motivo = getattr(ex, "reason", ex)
        raise F5Erro(f"Sem resposta do F5 em {host}: {motivo}")


def f5_login(host, usuario, senha):
    d = f5_req(host, "POST", "/mgmt/shared/authn/login",
               {"username": usuario, "password": senha, "loginProviderName": "tmos"})
    tok = (d.get("token") or {}).get("token")
    if not tok:
        raise F5Erro("O F5 não devolveu token de acesso.")
    dur = int((d.get("token") or {}).get("timeout") or 1200)
    return tok, time.time() + max(60, dur - 60)


def _f5_chave_sessao(req):
    return tok_hash(req.cookies.get(COOKIE) or "")[:32]


def f5_device(did):
    with closing(conectar()) as c:
        r = c.execute("SELECT * FROM f5_devices WHERE id=?", (did,)).fetchone()
    return dict(r) if r else None


def f5_token_do(req, dev, so_leitura=False):
    """Token do usuário desta sessão para este F5; para leitura, cai na conta F5_API_* se existir. None = pedir login."""
    k = (_f5_chave_sessao(req), dev["id"])
    with _f5_lock:
        t = _f5_tokens.get(k)
        if t and t["exp"] > time.time():
            return t["token"], t["usuario"]
    if so_leitura and os.environ.get("F5_API_USUARIO") and os.environ.get("F5_API_SENHA"):
        ks = ("__leitura__", dev["id"])
        with _f5_lock:
            t = _f5_tokens.get(ks)
            if t and t["exp"] > time.time():
                return t["token"], t["usuario"]
        tok, exp = f5_login(dev["host"], os.environ["F5_API_USUARIO"], os.environ["F5_API_SENHA"])
        with _f5_lock:
            _f5_tokens[ks] = {"token": tok, "exp": exp, "usuario": os.environ["F5_API_USUARIO"]}
        return tok, os.environ["F5_API_USUARIO"]
    return None, None


def _itens(d):
    return d.get("items") or []


def f5_ler_status(host, tok):
    st = {"lido": agora()}
    devs = _itens(f5_req(host, "GET", "/mgmt/tm/cm/device", token=tok))
    eu = next((x for x in devs if str(x.get("selfDevice")) == "true"), devs[0] if devs else {})
    st.update(nome=eu.get("name", ""), failover=(eu.get("failoverState") or "").upper(), versao=eu.get("version", ""),
              mgmt=eu.get("managementIp", ""), ha_par=[x.get("name") for x in devs if x is not eu])
    try:
        ss = f5_req(host, "GET", "/mgmt/tm/cm/sync-status", token=tok)
        ent = next(iter(ss["entries"].values()))["nestedStats"]["entries"]
        st["sync"] = ent["status"]["description"]
        st["sync_cor"] = ent.get("color", {}).get("description", "")
    except Exception:
        st["sync"] = "?"
    try:
        cpu = f5_req(host, "GET", "/mgmt/tm/sys/cpu", token=tok)
        tot = n = 0
        for e in cpu["entries"].values():
            info = next(v for k, v in e["nestedStats"]["entries"].items() if k.endswith("cpuInfo"))
            for core in info["nestedStats"]["entries"].values():
                tot += core["nestedStats"]["entries"]["fiveSecAvgRatio"]["value"]
                n += 1
        st["cpu"] = round(tot / n, 1) if n else None
    except Exception:
        st["cpu"] = None
    try:
        hi = f5_req(host, "GET", "/mgmt/tm/sys/host-info", token=tok)
        m = next(iter(hi["entries"].values()))["nestedStats"]["entries"]
        st["mem"] = round(m["memoryUsed"]["value"] / m["memoryTotal"]["value"] * 100, 1)
    except Exception:
        st["mem"] = None
    try:
        st["modulos"] = sorted(x["name"].upper() for x in _itens(f5_req(host, "GET", "/mgmt/tm/sys/provision", token=tok))
                               if x.get("level") not in (None, "none"))
    except Exception:
        st["modulos"] = []
    try:
        st["grupos"] = [x["name"] for x in _itens(f5_req(host, "GET", "/mgmt/tm/cm/device-group", token=tok))
                        if x.get("name") not in F5_GRUPOS_FORA]
    except Exception:
        st["grupos"] = []
    return st


def f5_ler_listas(host, tok):
    g = lambda c: _itens(f5_req(host, "GET", c, token=tok))  # noqa: E731
    out = {"particoes": [x["name"] for x in g("/mgmt/tm/auth/partition")]}
    mons = set()
    for t in F5_MONITOR_TIPOS:
        try:
            mons.update(x["name"] for x in g(f"/mgmt/tm/ltm/monitor/{t}?$select=name"))
        except F5Erro:
            pass
    out["monitores"] = sorted(mons)
    out["pools"] = [f"/{x['partition']}/{x['name']}" for x in g("/mgmt/tm/ltm/pool?$select=name,partition")]
    out["virtuals"] = [f"/{x['partition']}/{x['name']}" for x in g("/mgmt/tm/ltm/virtual?$select=name,partition")]
    for chave, cam in (("gtm_servers", "/mgmt/tm/gtm/server?$select=name"),
                       ("address_lists", "/mgmt/tm/security/firewall/address-list?$select=name,partition")):
        try:
            out[chave] = [(f"/{x['partition']}/{x['name']}" if chave == "address_lists" else x["name"]) for x in g(cam)]
        except F5Erro:
            out[chave] = None  # módulo não provisionado
    return out


# ---------- validação dos itens de uma mudança
def _porta(v):
    try:
        p = int(float(str(v).strip()))
        if 1 <= p <= 65535 and float(str(v).strip()) == p:
            return p
    except Exception:
        pass
    return None


def _ip(v):
    try:
        return str(ipaddress.ip_address(str(v).strip()))
    except Exception:
        return None


def _nome(v, rotulo):
    v = str(v or "").strip()
    if not F5_NOME_RE.fullmatch(v):
        raise ValueError(f"{rotulo} inválido: \"{v[:60]}\" (letras, números, . _ - :)")
    return v


def _membros(lista):
    out = []
    for i, m in enumerate(lista or [], 1):
        if not any(str(m.get(k) or "").strip() for k in ("nome", "ip", "porta")):
            continue
        ip = _ip(m.get("ip"))
        p = _porta(m.get("porta"))
        if not ip:
            raise ValueError(f"Node {i}: IP inválido \"{m.get('ip')}\".")
        if not p:
            raise ValueError(f"Node {i}: porta inválida \"{m.get('porta')}\" (1–65535).")
        nome = str(m.get("nome") or "").strip() or f"node_{ip}"
        out.append({"nome": _nome(nome, f"Nome do node {i}"), "ip": ip, "porta": p})
    return out


def f5_validar_item(it):
    """Normaliza um item. Levanta ValueError com mensagem para o usuário."""
    tipo = it.get("tipo")
    if tipo not in F5_TIPOS:
        raise ValueError("Tipo de item inválido.")
    part = str(it.get("particao") or "Common").strip()
    if not F5_PART_RE.fullmatch(part):
        raise ValueError(f"Partition inválida: \"{part}\".")
    out = {"tipo": tipo, "particao": part}

    def pool_de(p):
        p = p or {}
        lb = p.get("lb") or "round-robin"
        if lb not in F5_LB:
            raise ValueError(f"Método de balanceamento inválido: {lb}.")
        mon = str(p.get("monitor") or "tcp_half_open").strip()
        if mon and not re.fullmatch(r"[A-Za-z0-9_./\-]{1,120}( and [A-Za-z0-9_./\-]{1,120})*", mon):
            raise ValueError(f"Monitor inválido: {mon}.")
        return {"nome": _nome(p.get("nome"), "Nome do pool"), "descricao": f5_desc(p.get("descricao")), "lb": lb, "monitor": mon}

    def vip_de(v, com_pool):
        v = v or {}
        ip = _ip(v.get("ip"))
        p = _porta(v.get("porta"))
        if not ip:
            raise ValueError(f"IP do VIP inválido: \"{v.get('ip')}\".")
        if not p:
            raise ValueError(f"Porta do VIP inválida: \"{v.get('porta')}\".")
        proto = str(v.get("protocolo") or "tcp").lower()
        if proto not in ("tcp", "udp", "sctp", "any"):
            raise ValueError("Protocolo do VIP: tcp, udp, sctp ou any.")
        d = {"nome": _nome(v.get("nome"), "Nome do VIP"), "ip": ip, "porta": p, "protocolo": proto,
             "descricao": f5_desc(v.get("descricao")), "auto_last_hop": bool(v.get("auto_last_hop"))}
        if com_pool and v.get("pool"):
            pl = str(v["pool"]).strip()
            if not re.fullmatch(r"/?[A-Za-z0-9_\-]+/[A-Za-z0-9_.:\-]+|[A-Za-z0-9_.:\-]+", pl):
                raise ValueError(f"Pool do VIP inválido: {pl}.")
            d["pool"] = pl
        return d

    if tipo == "vip_pool":
        out["pool"] = pool_de(it.get("pool"))
        out["membros"] = _membros(it.get("membros"))
        if not out["membros"]:
            raise ValueError("Cadastre pelo menos um node no pool.")
        out["vip"] = vip_de(it.get("vip"), False)
    elif tipo == "pool":
        out["pool"] = pool_de(it.get("pool"))
        out["membros"] = _membros(it.get("membros"))
    elif tipo == "membros":
        out["pool_nome"] = _nome(it.get("pool_nome"), "Pool")
        out["membros"] = _membros(it.get("membros"))
        if not out["membros"]:
            raise ValueError("Cadastre pelo menos um node.")
    elif tipo == "node":
        nodes = []
        for i, n in enumerate(it.get("nodes") or [], 1):
            if not str(n.get("ip") or "").strip() and not str(n.get("nome") or "").strip():
                continue
            ip = _ip(n.get("ip"))
            if not ip:
                raise ValueError(f"Node {i}: IP inválido \"{n.get('ip')}\".")
            nodes.append({"nome": _nome(n.get("nome") or f"node_{ip}", f"Nome do node {i}"), "ip": ip,
                          "descricao": f5_desc(n.get("descricao"))})
        if not nodes:
            raise ValueError("Cadastre pelo menos um node.")
        out["nodes"] = nodes
    elif tipo == "vip":
        out["vip"] = vip_de(it.get("vip"), True)
    elif tipo == "gtm":
        out["pool_nome"] = _nome(it.get("pool_nome"), "Nome do pool GTM")
        try:
            ttl = int(str(it.get("ttl", 0)).strip() or 0)
            assert 0 <= ttl <= 4294967295
        except Exception:
            raise ValueError("TTL inválido (número inteiro de segundos).")
        out["ttl"] = ttl
        out["vip_nome"] = _nome(it.get("vip_nome"), "Virtual Server")
        srv = [s.strip() for s in (it.get("servidores") or []) if str(s).strip()]
        if not srv:
            raise ValueError("Escolha pelo menos um servidor GTM.")
        out["servidores"] = [_nome(s, "Servidor GTM") for s in srv]
        w = it.get("wideip") or {}
        if w.get("nome"):
            nome = str(w["nome"]).strip().rstrip(".")
            if not re.fullmatch(r"(?=.{3,253}$)([A-Za-z0-9_*]([A-Za-z0-9_\-]{0,61}[A-Za-z0-9_])?\.)+[A-Za-z0-9\-]{1,63}", nome):
                raise ValueError(f"Wide IP precisa ser um domínio (FQDN): \"{nome}\".")
            out["wideip"] = {"nome": nome, "descricao": f5_desc(w.get("descricao"))}
    elif tipo == "address_list":
        out["lista"] = _nome(str(it.get("lista") or "").split("/")[-1], "Address List")
        ends, ruins = [], []
        for x in re.split(r"[\s,;]+", it.get("enderecos") if isinstance(it.get("enderecos"), str) else " ".join(it.get("enderecos") or [])):
            if not x:
                continue
            try:
                n = ipaddress.ip_network(x if "/" in x else x + ("/128" if ":" in x else "/32"), strict=False)
                s = str(n)
                if s not in ends:
                    ends.append(s)
            except ValueError:
                ruins.append(x)
        if ruins:
            raise ValueError("IP/CIDR inválido: " + ", ".join(ruins[:5]))
        if not ends:
            raise ValueError("Informe pelo menos um IP ou CIDR.")
        out["enderecos"] = ends
    return out


def f5_resumo_item(it):
    t = it["tipo"]
    if t == "vip_pool":
        return f"{it['pool']['nome']} ({len(it['membros'])} nodes) + {it['vip']['nome']} {it['vip']['ip']}:{it['vip']['porta']}"
    if t == "pool":
        return f"{it['pool']['nome']} ({len(it['membros'])} nodes)"
    if t == "membros":
        return f"{it['pool_nome']} +{len(it['membros'])} nodes"
    if t == "node":
        return ", ".join(n["nome"] for n in it["nodes"][:3]) + (" …" if len(it["nodes"]) > 3 else "")
    if t == "vip":
        return f"{it['vip']['nome']} {it['vip']['ip']}:{it['vip']['porta']}"
    if t == "gtm":
        return it["pool_nome"] + (f" + {it['wideip']['nome']}" if it.get("wideip") else "")
    if t == "address_list":
        return f"{it['lista']} +{len(it['enderecos'])} IPs"
    return ""


# ---------- pré-checagem e plano
def _p(part, nome):
    return f"~{part}~{nome}"


def f5_precheck(host, tok, itens):
    """Só leitura. Devolve (checks, ops, tmsh, info). ops = lista de chamadas REST na ordem."""
    g = lambda c: _itens(f5_req(host, "GET", c, token=tok))  # noqa: E731
    checks, ops, tmsh = [], [], []

    def chk(nivel, titulo, detalhe=""):
        checks.append({"nivel": nivel, "titulo": titulo, "detalhe": detalhe})

    st = f5_ler_status(host, tok)
    if st["failover"] == "ACTIVE":
        chk("ok", f"{st['nome'] or host} está ACTIVE")
    else:  # mudança só no ACTIVE (Standalone também responde ACTIVE): evita criar objeto na caixa errada
        par = ", ".join(st.get("ha_par") or [])
        chk("erro", f"{st['nome'] or host} está {st['failover'] or 'com failover desconhecido'}: mudanças só no ACTIVE",
            f"Faça a mudança no BIG-IP ACTIVE do par{' (' + par + ')' if par else ''}; o sync leva para este.")
    parts = {x["name"] for x in g("/mgmt/tm/auth/partition")}
    pools = {(x["partition"], x["name"]) for x in g("/mgmt/tm/ltm/pool?$select=name,partition")}
    vs = g("/mgmt/tm/ltm/virtual?$select=name,partition,destination")
    vnames = {(x["partition"], x["name"]) for x in vs}
    dests = {}
    for x in vs:
        d = str(x.get("destination", "")).split("/")[-1]
        dests[d] = f"/{x['partition']}/{x['name']}"
    nodes = g("/mgmt/tm/ltm/node?$select=name,partition,address")
    node_por_ip = {str(x.get("address", "")).split("%")[0]: (x["partition"], x["name"]) for x in nodes}
    node_nomes = {(x["partition"], x["name"]) for x in nodes}
    novos_pools, novos_vs, novos_nodes = set(), set(), {}

    def membros_ops(part, pool, membros, rotulo):
        lista, tl = [], []
        for m in membros:
            ex = node_por_ip.get(m["ip"]) or (novos_nodes.get(m["ip"]))
            if ex and ex[1] != m["nome"]:
                chk("aviso", f"{m['ip']} já existe como node {ex[1]}", f"{rotulo}: o membro usa o node existente ({ex[1]}:{m['porta']}).")
                lista.append({"name": f"/{ex[0]}/{ex[1]}:{m['porta']}"})
                tl.append(f"/{ex[0]}/{ex[1]}:{m['porta']}")
            else:
                if (part, m["nome"]) in node_nomes and not ex:
                    chk("erro", f"Já existe node {m['nome']} com outro IP", f"{rotulo}: troque o nome do node {m['ip']}.")
                lista.append({"name": f"{m['nome']}:{m['porta']}", "address": m["ip"]})
                tl.append(f"{m['nome']}:{m['porta']} {{ address {m['ip']} }}")
                novos_nodes[m["ip"]] = (part, m["nome"])
        return lista, tl

    def pool_ops(part, p, membros, n):
        if (part, p["nome"]) in pools or (part, p["nome"]) in novos_pools:
            chk("erro", f"Pool /{part}/{p['nome']} já existe", "Escolha outro nome ou use \"Adicionar nodes a um pool\".")
        novos_pools.add((part, p["nome"]))
        lista, tl = membros_ops(part, p["nome"], membros, f"item {n}")
        body = {"name": p["nome"], "partition": part, "loadBalancingMode": p["lb"], "monitor": p["monitor"] or None,
                "description": p["descricao"] or None, "members": lista}
        ops.append({"acao": "Criar pool", "objeto": f"/{part}/{p['nome']}", "detalhe": f"{p['lb']} · {p['monitor']} · {len(lista)} membros",
                    "metodo": "POST", "url": "/mgmt/tm/ltm/pool", "body": {k: v for k, v in body.items() if v is not None}})
        tmsh.append(f"create ltm pool /{part}/{p['nome']} {{ load-balancing-mode {p['lb']}"
                    + (f" monitor {p['monitor']}" if p["monitor"] else "")
                    + (f" description \"{p['descricao']}\"" if p["descricao"] else "")
                    + (" members add { " + " ".join(tl) + " }" if tl else "") + " }")

    def vip_ops(part, v, pool_ref, n):
        if (part, v["nome"]) in vnames or (part, v["nome"]) in novos_vs:
            chk("erro", f"Virtual Server /{part}/{v['nome']} já existe", f"item {n}: escolha outro nome.")
        novos_vs.add((part, v["nome"]))
        dest = f"{v['ip']}:{v['porta']}"
        if dest in dests:
            chk("erro", f"{dest} já é usado por {dests[dest]}", f"item {n}: o IP:porta do VIP precisa estar livre.")
        else:
            chk("ok", f"{dest} livre")
        dests[dest] = f"/{part}/{v['nome']}"
        body = {"name": v["nome"], "partition": part, "destination": f"/{part}/{dest}", "ipProtocol": v["protocolo"],
                "mask": "255.255.255.255", "autoLasthop": "enabled" if v["auto_last_hop"] else "default"}
        if v["descricao"]:
            body["description"] = v["descricao"]
        if pool_ref:
            body["pool"] = pool_ref
        ops.append({"acao": "Criar VIP", "objeto": f"/{part}/{v['nome']}",
                    "detalhe": f"{dest} {v['protocolo']}" + (f" · pool {pool_ref}" if pool_ref else "") + (" · auto last hop" if v["auto_last_hop"] else ""),
                    "metodo": "POST", "url": "/mgmt/tm/ltm/virtual", "body": body})
        tmsh.append(f"create ltm virtual /{part}/{v['nome']} {{ destination {dest} ip-protocol {v['protocolo']} mask 255.255.255.255"
                    + (f" pool {pool_ref}" if pool_ref else "") + f" auto-lasthop {body['autoLasthop']}"
                    + (f" description \"{v['descricao']}\"" if v["descricao"] else "") + " }")

    precisa_gtm = any(i["tipo"] == "gtm" for i in itens)
    precisa_afm = any(i["tipo"] == "address_list" for i in itens)
    if precisa_gtm or precisa_afm:
        prov = {x["name"]: x.get("level") for x in g("/mgmt/tm/sys/provision")}
        if precisa_gtm:
            (chk("ok", "Módulo GTM ativo") if prov.get("gtm") not in (None, "none")
             else chk("erro", "Este BIG-IP não tem o módulo GTM provisionado", "Escolha um BIG-IP com GTM."))
        if precisa_afm:
            (chk("ok", "Módulo AFM ativo") if prov.get("afm") not in (None, "none")
             else chk("erro", "Este BIG-IP não tem o módulo AFM provisionado", "Address List de firewall precisa do AFM."))
    gtm_srv = None
    for n, it in enumerate(itens, 1):
        part, t = it["particao"], it["tipo"]
        if part not in parts:
            chk("erro", f"Partition {part} não existe neste F5", f"item {n}")
        if t in ("vip_pool", "pool"):
            pool_ops(part, it["pool"], it["membros"], n)
            if t == "vip_pool":
                vip_ops(part, it["vip"], f"/{part}/{it['pool']['nome']}", n)
        elif t == "vip":
            pr = it["vip"].get("pool")
            if pr:
                pr = pr if pr.startswith("/") else f"/{part}/{pr}"
                pp = tuple(pr.strip("/").split("/", 1))
                if pp not in pools and pp not in novos_pools:
                    chk("erro", f"Pool {pr} não existe", f"item {n}: o VIP aponta para um pool que não existe.")
            vip_ops(part, it["vip"], pr, n)
        elif t == "membros":
            if (part, it["pool_nome"]) not in pools and (part, it["pool_nome"]) not in novos_pools:
                chk("erro", f"Pool /{part}/{it['pool_nome']} não existe", f"item {n}")
            atuais = set()
            try:
                atuais = {x["name"] for x in g(f"/mgmt/tm/ltm/pool/{_p(part, it['pool_nome'])}/members?$select=name")}
            except F5Erro:
                pass
            lista, tl = membros_ops(part, it["pool_nome"], it["membros"], f"item {n}")
            for m, txt in zip(lista, tl):
                if m["name"].split("/")[-1] in atuais:
                    chk("erro", f"{m['name']} já é membro de {it['pool_nome']}", f"item {n}")
                ops.append({"acao": "Adicionar membro", "objeto": f"/{part}/{it['pool_nome']}", "detalhe": m["name"],
                            "metodo": "POST", "url": f"/mgmt/tm/ltm/pool/{_p(part, it['pool_nome'])}/members",
                            "body": {**m, **({"partition": part} if "address" in m else {})}})
            if tl:
                tmsh.append(f"modify ltm pool /{part}/{it['pool_nome']} {{ members add {{ {' '.join(tl)} }} }}")
        elif t == "node":
            for nd in it["nodes"]:
                ex = node_por_ip.get(nd["ip"])
                if (part, nd["nome"]) in node_nomes:
                    chk("erro", f"Node /{part}/{nd['nome']} já existe", f"item {n}")
                elif ex:
                    chk("erro", f"{nd['ip']} já existe como node {ex[1]}", f"item {n}: o F5 não aceita dois nodes com o mesmo IP.")
                body = {"name": nd["nome"], "partition": part, "address": nd["ip"]}
                if nd["descricao"]:
                    body["description"] = nd["descricao"]
                ops.append({"acao": "Criar node", "objeto": f"/{part}/{nd['nome']}", "detalhe": nd["ip"],
                            "metodo": "POST", "url": "/mgmt/tm/ltm/node", "body": body})
                tmsh.append(f"create ltm node /{part}/{nd['nome']} {{ address {nd['ip']} }}")
        elif t == "gtm":
            if gtm_srv is None:
                try:
                    gtm_srv = {x["name"] for x in g("/mgmt/tm/gtm/server?$select=name")}
                except F5Erro:
                    gtm_srv = set()
            falta = [s for s in it["servidores"] if s not in gtm_srv]
            if falta:
                chk("erro", "Servidor GTM não encontrado: " + ", ".join(falta), f"item {n}")
            for sv in it["servidores"]:
                if sv in falta:
                    continue
                try:
                    vss = {x["name"] for x in g(f"/mgmt/tm/gtm/server/~Common~{sv}/virtual-servers?$select=name")}
                except F5Erro:
                    vss = set()
                if it["vip_nome"] not in vss and f"/{part}/{it['vip_nome']}" not in vss:
                    criado_aqui = (part, it["vip_nome"]) in novos_vs
                    chk("aviso", f"{it['vip_nome']} ainda não aparece no servidor GTM {sv}",
                        "O VIP está sendo criado nesta mesma mudança: aplique e faça o Sync do LTM antes do GTM (crie o GTM numa mudança "
                        "separada)." if criado_aqui else
                        "Confira se o virtual server existe e foi descoberto pelo GTM (Sync feito?). Senão o F5 recusa o membro.")
            try:
                existe = any(x["name"] == it["pool_nome"] and x.get("partition") == part
                             for x in g("/mgmt/tm/gtm/pool/a?$select=name,partition"))
            except F5Erro:
                existe = False
            if existe:
                chk("erro", f"Pool GTM {it['pool_nome']} já existe", f"item {n}")
            membros = [{"name": f"/Common/{s}:/{part}/{it['vip_nome']}", "memberOrder": i} for i, s in enumerate(it["servidores"])]
            ops.append({"acao": "Criar pool GTM (A)", "objeto": f"/{part}/{it['pool_nome']}",
                        "detalhe": f"ttl {it['ttl']} · " + ", ".join(it["servidores"]),
                        "metodo": "POST", "url": "/mgmt/tm/gtm/pool/a",
                        "body": {"name": it["pool_nome"], "partition": part, "ttl": it["ttl"], "members": membros}})
            tmsh.append(f"create gtm pool a /{part}/{it['pool_nome']} {{ members add {{ "
                        + " ".join(f"{s}:/{part}/{it['vip_nome']} {{ member-order {i} }}" for i, s in enumerate(it["servidores"], 1))
                        + f" }} ttl {it['ttl']} }}")
            if it.get("wideip"):
                w = it["wideip"]
                body = {"name": w["nome"], "partition": part, "pools": [{"name": it["pool_nome"], "partition": part}]}
                if w["descricao"]:
                    body["description"] = w["descricao"]
                ops.append({"acao": "Criar Wide IP (A)", "objeto": f"/{part}/{w['nome']}", "detalhe": f"pool {it['pool_nome']}",
                            "metodo": "POST", "url": "/mgmt/tm/gtm/wideip/a", "body": body})
                tmsh.append(f"create gtm wideip a /{part}/{w['nome']} {{ pools add {{ /{part}/{it['pool_nome']} }}"
                            + (f" description \"{w['descricao']}\"" if w["descricao"] else "") + " }")
        elif t == "address_list":
            try:
                al = f5_req(host, "GET", f"/mgmt/tm/security/firewall/address-list/{_p(part, it['lista'])}", token=tok)
            except F5Erro as ex:
                chk("erro", f"Address List /{part}/{it['lista']} não encontrada", str(ex)[:200])
                continue
            atuais = [a["name"] for a in (al.get("addresses") or [])]
            novos = [e for e in it["enderecos"] if e not in atuais]
            rep = [e for e in it["enderecos"] if e in atuais]
            if rep:
                chk("aviso", f"{len(rep)} endereço(s) já estavam na lista e serão ignorados", ", ".join(rep[:8]))
            if not novos:
                chk("aviso", f"Nada novo para a Address List {it['lista']}")
                continue
            ops.append({"acao": "Adicionar à Address List", "objeto": f"/{part}/{it['lista']}", "detalhe": ", ".join(novos),
                        "metodo": "PATCH", "url": f"/mgmt/tm/security/firewall/address-list/{_p(part, it['lista'])}",
                        "body": {"addresses": [{"name": a} for a in atuais + novos]}})
            tmsh.append(f"modify security firewall address-list /{part}/{it['lista']} {{ addresses add {{ {' '.join(novos)} }} }}")
    if not any(c["nivel"] == "erro" for c in checks) and ops:
        chk("ok", f"{len(ops)} alteração(ões) prontas para aplicar")
    if not ops:
        chk("erro", "Nada para aplicar")
    return checks, ops, "\n".join(tmsh), {"failover": st["failover"], "nome": st["nome"], "grupos": st.get("grupos", []), "sync": st.get("sync")}


def f5_aplicar_transacao(host, tok, ops):
    """Tudo numa transação: se uma falhar, nada é criado. Devolve (ok, passos, erro)."""
    passos = []
    t0 = time.time()
    tr = f5_req(host, "POST", "/mgmt/tm/transaction", {}, token=tok)
    tid = tr.get("transId")
    if not tid:
        raise F5Erro("O F5 não abriu a transação.")
    passos.append({"texto": f"transação {tid} aberta", "ms": int((time.time() - t0) * 1000)})
    hdr = {"X-F5-REST-Coordination-Id": str(tid)}
    for op in ops:
        t1 = time.time()
        try:
            f5_req(host, op["metodo"], op["url"], op["body"], token=tok, extra=hdr)
        except F5Erro as ex:
            try:
                f5_req(host, "DELETE", f"/mgmt/tm/transaction/{tid}", token=tok)
            except Exception:
                pass
            passos.append({"texto": f"{op['acao']} {op['objeto']}: recusado", "ms": int((time.time() - t1) * 1000), "erro": True})
            return False, passos, f"{op['acao']} {op['objeto']}: {ex}"
        passos.append({"texto": f"{op['acao']} {op['objeto']} (na fila)", "ms": int((time.time() - t1) * 1000)})
    t1 = time.time()
    try:
        r = f5_req(host, "PATCH", f"/mgmt/tm/transaction/{tid}", {"state": "VALIDATING"}, token=tok, timeout=180)
    except F5Erro as ex:
        passos.append({"texto": "commit recusado pelo F5 — nada foi aplicado", "ms": int((time.time() - t1) * 1000), "erro": True})
        return False, passos, str(ex)
    estado = r.get("state", "")
    if estado not in ("COMPLETED", ""):
        passos.append({"texto": f"commit: {estado} — nada foi aplicado", "ms": int((time.time() - t1) * 1000), "erro": True})
        return False, passos, r.get("failureReason") or r.get("errorMessage") or estado
    passos.append({"texto": "transação confirmada (commit)", "ms": int((time.time() - t1) * 1000)})
    return True, passos, None


# ---------- planilhas (.xlsx)
F5_PLANILHAS = {
    "vip_pool": ["pool_partition", "pool_name", "pool_description", "load_balancing_mode", "monitor", "vip_name", "vip_ip",
                 "vip_port", "vip_description", "vip_protocol", "auto_last_hop", "node_name", "node_ip", "node_port"],
    "gtm": ["virtual_server_partition", "pool_name", "virtual_server_name", "ttl_value", "gtm_servers", "wide_ip_name", "wide_ip_description"],
    "vip": ["virtual_server_partition", "virtual_server_name", "virtual_server_ip", "virtual_server_port", "virtual_server_protocol",
            "virtual_server_description", "auto_last_hop"],
    "pool": ["pool_partition", "pool_name", "pool_description", "load_balancing_mode", "monitor", "node_name", "node_ip", "node_port"],
    "membros": ["pool_partition", "pool_name", "node_name", "node_ip", "node_port"],
    "node": ["node_partition", "name", "ip"],
}
F5_PLANILHA_EX = {
    "vip_pool": ["Common", "pool_app_80", "Aplicacao exemplo", "round-robin", "tcp_half_open", "vs_app_80", "10.10.10.100", 80,
                 "Aplicacao exemplo", "tcp", "enabled", "node_10.10.10.11", "10.10.10.11", 80],
    "gtm": ["Common", "pool_app.dominio.com.br", "vs_app_80", 0, "server01.dominio.com.br, server02.dominio.com.br",
            "app.dominio.com.br", "Wide IP exemplo"],
    "vip": ["Common", "vs_app_80", "10.10.10.100", 80, "tcp", "Aplicacao exemplo", "enabled"],
    "pool": ["Common", "pool_app_80", "Aplicacao exemplo", "round-robin", "tcp_half_open", "node_10.10.10.11", "10.10.10.11", 80],
    "membros": ["Common", "pool_app_80", "node_10.10.10.12", "10.10.10.12", 80],
    "node": ["Common", "node_10.10.10.13", "10.10.10.13"],
}


def _alh(v):
    return str(v or "").strip().lower() in ("enabled", "enable", "sim", "s", "true", "1", "yes", "y")


def f5_ler_planilha(conteudo, tipo):
    """Lê o .xlsx e devolve (itens, linhas[{linha, status, msg}])."""
    import openpyxl
    wb = openpyxl.load_workbook(io.BytesIO(conteudo), read_only=True, data_only=True)
    ws = wb.worksheets[0]
    rows = list(ws.iter_rows(values_only=True))
    if not rows:
        raise ValueError("Planilha vazia.")
    cab = [str(c or "").strip().lower() for c in rows[0]]
    faltam = [c for c in F5_PLANILHAS[tipo] if c not in cab and c not in ("pool_description", "vip_description", "virtual_server_description",
                                                                             "wide_ip_description", "wide_ip_name", "node_partition")]
    if faltam:
        raise ValueError("Faltam colunas: " + ", ".join(faltam) + ". Baixe o modelo para ver o formato.")
    linhas, regs = [], []
    for n, r in enumerate(rows[1:], 2):
        d = {cab[i]: (v if not isinstance(v, str) else v.strip()) for i, v in enumerate(r) if i < len(cab) and cab[i]}
        if not any(v not in (None, "") for v in d.values()):
            continue
        regs.append((n, d))
    itens = []
    def ok(n, msg="ok"):
        linhas.append({"linha": n, "status": "ok", "msg": msg})
    def ruim(n, msg):
        linhas.append({"linha": n, "status": "erro", "msg": msg})
    if tipo in ("vip_pool", "pool", "membros"):
        grupos, ordem = {}, []
        ultimo = {}
        for n, d in regs:
            if tipo == "pool" and not d.get("pool_name"):  # linha sem pool_name continua o pool anterior
                d = {**ultimo, **{k: v for k, v in d.items() if v not in (None, "")}}
            ultimo = d
            chave = (d.get("pool_partition") or "Common", d.get("pool_name"), d.get("vip_name") if tipo == "vip_pool" else "")
            if chave not in grupos:
                grupos[chave] = []
                ordem.append(chave)
            grupos[chave].append((n, d))
        for chave in ordem:
            lin = grupos[chave]
            d0 = lin[0][1]
            membros, ruins = [], 0
            for n, d in lin:
                try:
                    if any(d.get(k) not in (None, "") for k in ("node_ip", "node_port", "node_name")):
                        membros += _membros([{"nome": d.get("node_name"), "ip": d.get("node_ip"), "porta": d.get("node_port")}])
                    ok(n)
                except ValueError as ex:
                    ruim(n, str(ex).replace("Node 1: ", ""))
                    ruins += 1
            it = {"tipo": tipo, "particao": chave[0], "membros": membros}
            if tipo == "membros":
                it["pool_nome"] = chave[1]
            else:
                it["pool"] = {"nome": chave[1], "descricao": d0.get("pool_description"), "lb": d0.get("load_balancing_mode") or "round-robin",
                              "monitor": d0.get("monitor") or "tcp_half_open"}
            if tipo == "vip_pool":
                it["vip"] = {"nome": d0.get("vip_name"), "ip": d0.get("vip_ip"), "porta": d0.get("vip_port"), "protocolo": d0.get("vip_protocol") or "tcp",
                             "descricao": d0.get("vip_description"), "auto_last_hop": _alh(d0.get("auto_last_hop"))}
            try:
                if ruins:
                    raise ValueError(f"{ruins} linha(s) com erro no grupo")
                itens.append(f5_validar_item(it))
            except ValueError as ex:
                for x in linhas:
                    if x["linha"] == lin[0][0]:
                        x.update(status="erro", msg=str(ex))
    else:
        for n, d in regs:
            try:
                if tipo == "vip":
                    it = {"tipo": "vip", "particao": d.get("virtual_server_partition") or "Common",
                          "vip": {"nome": d.get("virtual_server_name"), "ip": d.get("virtual_server_ip"), "porta": d.get("virtual_server_port"),
                                  "protocolo": d.get("virtual_server_protocol") or "tcp", "descricao": d.get("virtual_server_description"),
                                  "auto_last_hop": _alh(d.get("auto_last_hop"))}}
                elif tipo == "gtm":
                    it = {"tipo": "gtm", "particao": d.get("virtual_server_partition") or "Common", "pool_nome": d.get("pool_name"),
                          "ttl": d.get("ttl_value") or 0, "vip_nome": d.get("virtual_server_name"),
                          "servidores": [s for s in re.split(r"\s*,\s*", str(d.get("gtm_servers") or "")) if s],
                          "wideip": {"nome": d.get("wide_ip_name"), "descricao": d.get("wide_ip_description")} if d.get("wide_ip_name") else None}
                else:
                    it = {"tipo": "node", "particao": d.get("node_partition") or "Common",
                          "nodes": [{"nome": d.get("name"), "ip": d.get("ip")}]}
                itens.append(f5_validar_item(it))
                ok(n)
            except ValueError as ex:
                ruim(n, str(ex))
    for x in linhas:
        if x["status"] == "ok":
            raw = next((d for nn, d in regs if nn == x["linha"]), {})
            orig = " ".join(str(raw.get(k) or "") for k in raw if "description" in k)
            if orig and f5_desc(orig) != orig:
                x.update(status="aviso", msg="descrição com acento/símbolo: será adaptada")
    return itens, sorted(linhas, key=lambda x: x["linha"])


def f5_modelo_xlsx(tipo):
    import openpyxl
    from openpyxl.styles import Font, PatternFill
    wb = openpyxl.Workbook()
    ws = wb.active
    ws.title = F5_TIPOS[tipo][:31]
    ws.append(F5_PLANILHAS[tipo])
    ws.append(F5_PLANILHA_EX[tipo])
    for c in ws[1]:
        c.font = Font(name="Arial", bold=True, color="FFFFFF")
        c.fill = PatternFill("solid", fgColor="1F2937")
    for c in ws[2]:
        c.font = Font(name="Arial", color="0000FF")
    for i, col in enumerate(F5_PLANILHAS[tipo], 1):
        ws.column_dimensions[openpyxl.utils.get_column_letter(i)].width = max(14, len(col) + 4)
    leg = wb.create_sheet("Como preencher")
    for linha in (["Linha 2 da primeira aba é um EXEMPLO (azul): troque pelos seus dados e acrescente linhas abaixo."],
                  ["auto_last_hop: enabled ou default. Portas: 1 a 65535. Descrições: acentos e símbolos são removidos."]):
        leg.append(linha)
    buf = io.BytesIO()
    wb.save(buf)
    return buf.getvalue()


# ---------- rotas
def _f5_pub(d):
    return {**{k: d[k] for k in ("id", "nome", "host", "site", "obs", "criado")}, "status": _f5_status.get(d["id"])}


def _f5_mud(r):
    d = dict(r)
    d["itens"] = json.loads(d["itens"] or "[]")
    d["resultado"] = json.loads(d["resultado"]) if d.get("resultado") else None
    return d


async def f5_historico(req):
    """Histórico paginado de mudanças do F5: ?pagina=&de=&ate=&situacao=aplicada|falhou|rascunho&device=&busca="""
    q = req.query_params
    tab = ("(SELECT m.*, d.nome AS device_nome, COALESCE(NULLIF(m.aplicado,''), m.criado) AS quando FROM f5_mudancas m "
           "LEFT JOIN f5_devices d ON d.id=m.device_id) AS fm")
    w, a = _filtro_datas(req, "quando")
    sit = q.get("situacao") or ""
    if sit == "aplicada":
        w.append("status='aplicada'")
    elif sit == "falhou":
        w.append("status<>'aplicada' AND resultado LIKE '%\"ok\": false%'")
    elif sit == "rascunho":
        w.append("status<>'aplicada' AND (resultado IS NULL OR resultado='' OR resultado NOT LIKE '%\"ok\": false%')")
    if (q.get("device") or "").isdigit():
        w.append("device_id=?"); a.append(int(q["device"]))
    r = _log_pagina(req, tab, w, a, ["nome", "device_nome", "criado_por", "aplicado_por", "itens"])
    r["itens"] = [_f5_mud(x) for x in r["itens"]]
    with closing(conectar()) as c:
        r["devices"] = [dict(x) for x in c.execute("SELECT id, nome FROM f5_devices ORDER BY nome COLLATE NOCASE")]
    return j(r)


async def f5_lista_devices(req):
    with closing(conectar()) as c:
        devs = [_f5_pub(dict(r)) for r in c.execute("SELECT * FROM f5_devices ORDER BY nome COLLATE NOCASE")]
        muds = [_f5_mud(r) for r in c.execute("SELECT m.*, d.nome AS device_nome FROM f5_mudancas m LEFT JOIN f5_devices d ON d.id=m.device_id "
                                               "ORDER BY m.id DESC LIMIT 200")]
    k = _f5_chave_sessao(req)
    with _f5_lock:
        conectados = [d for (s, d), t in _f5_tokens.items() if s == k and t["exp"] > time.time()]
    return j({"ok": True, "devices": devs, "mudancas": muds, "tipos": F5_TIPOS, "lb": F5_LB, "conectados": conectados,
              "conta_leitura": bool(os.environ.get("F5_API_USUARIO") and os.environ.get("F5_API_SENHA")),
              "operador": pode(req, "operador"), "admin": pode(req, "admin")})


def _f5_valida_device(d):
    nome = str(d.get("nome") or "").strip()[:60]
    host = str(d.get("host") or "").strip()
    if not nome:
        return "Dê um nome ao BIG-IP.", None
    if not api_host_ok(host):
        return "IP de gerência inválido (IP ou nome, opcionalmente :porta).", None
    return None, {"nome": nome, "host": host, "site": str(d.get("site") or "").strip()[:30], "obs": str(d.get("obs") or "").strip()[:200]}


async def f5_device_criar(req):
    if (e := so_admin(req)):
        return erro(e, 403)
    err, campos = _f5_valida_device(await corpo(req))
    if err:
        return erro(err)
    with _db_lock, closing(conectar()) as c, c:
        cur = c.execute("INSERT INTO f5_devices(nome, host, site, obs, criado) VALUES(?,?,?,?,?)",
                        (campos["nome"], campos["host"], campos["site"], campos["obs"], agora()))
    auditar(req, "f5", "cadastrou BIG-IP", f"{campos['nome']} ({campos['host']})")
    return j({"ok": True, "id": cur.lastrowid})


async def f5_device_alterar(req):
    if (e := so_admin(req)):
        return erro(e, 403)
    did = req.path_params["id"]
    err, campos = _f5_valida_device(await corpo(req))
    if err:
        return erro(err)
    with _db_lock, closing(conectar()) as c, c:
        c.execute("UPDATE f5_devices SET nome=?, host=?, site=?, obs=? WHERE id=?", (campos["nome"], campos["host"], campos["site"], campos["obs"], did))
    _f5_status.pop(did, None)
    auditar(req, "f5", "alterou BIG-IP", f"{campos['nome']} ({campos['host']})")
    return j({"ok": True})


async def f5_device_apagar(req):
    if (e := so_admin(req)):
        return erro(e, 403)
    did = req.path_params["id"]
    with _db_lock, closing(conectar()) as c, c:
        r = c.execute("SELECT nome FROM f5_devices WHERE id=?", (did,)).fetchone()
        if not r:
            return erro("BIG-IP não encontrado.", 404)
        c.execute("DELETE FROM f5_devices WHERE id=?", (did,))
    auditar(req, "f5", "apagou BIG-IP", r["nome"])
    return j({"ok": True})


def _f5_pedir_login(dev):
    return j({"ok": False, "precisa_login": True, "device": dev["nome"],
              "erro": f"Entre com o seu usuário do F5 para acessar {dev['nome']}."}, 401)


async def f5_login_rota(req):
    if (e := exigir_operador(req)):
        return erro(e, 403)
    dev = f5_device(req.path_params["id"])
    if not dev:
        return erro("BIG-IP não encontrado.", 404)
    d = await corpo(req)
    usuario, senha = str(d.get("usuario") or "").strip(), str(d.get("senha") or "")
    if not usuario or not senha:
        return erro("Informe usuário e senha do F5.")
    chave = "f5login:" + ip_cliente(req)
    if bloqueado(chave):
        return erro("Muitas tentativas. Aguarde alguns minutos.", 429)
    try:
        tok, exp = await run_in_threadpool(f5_login, dev["host"], usuario, senha)
    except F5Erro as ex:
        if ex.status in (401, 403):
            registra_falha(chave)
            auditar(req, "f5", "login no F5 recusado", dev["nome"], {"usuario_f5": usuario}, resultado="falhou", sev="aviso")
            return erro("Usuário ou senha do F5 incorretos.", 401)
        return erro(str(ex), 502)
    limpa_falha(chave)
    with _f5_lock:
        _f5_tokens[(_f5_chave_sessao(req), dev["id"])] = {"token": tok, "exp": exp, "usuario": usuario}
    auditar(req, "f5", "entrou no F5", dev["nome"], {"usuario_f5": usuario})
    return j({"ok": True, "usuario": usuario})


async def f5_status_rota(req):
    dev = f5_device(req.path_params["id"])
    if not dev:
        return erro("BIG-IP não encontrado.", 404)
    try:
        tok, _ = await run_in_threadpool(f5_token_do, req, dev, True)
    except F5Erro as ex:
        return erro(f"Conta de leitura (F5_API_USUARIO): {ex}", 502)
    if not tok:
        return _f5_pedir_login(dev)
    try:
        st = await run_in_threadpool(uma_vez, "f5st:" + dev["host"].lower(), lambda: f5_ler_status(dev["host"], tok))
    except F5Erro as ex:
        _f5_status[dev["id"]] = {"erro": str(ex), "lido": agora()}
        return erro(str(ex), 502)
    _f5_status[dev["id"]] = st
    return j({"ok": True, "status": st})


async def f5_listas_rota(req):
    dev = f5_device(req.path_params["id"])
    if not dev:
        return erro("BIG-IP não encontrado.", 404)
    tok, _ = await run_in_threadpool(f5_token_do, req, dev, True)
    if not tok:
        return _f5_pedir_login(dev)
    try:
        return j({"ok": True, "listas": await run_in_threadpool(f5_ler_listas, dev["host"], tok)})
    except F5Erro as ex:
        return erro(str(ex), 502)


async def f5_mudanca_criar(req):
    if (e := exigir_operador(req)):
        return erro(e, 403)
    d = await corpo(req)
    dev = f5_device(d.get("device_id"))
    if not dev:
        return erro("Escolha o BIG-IP.")
    fo = (_f5_status.get(dev["id"]) or {}).get("failover") or ""
    if fo != "ACTIVE":
        return erro(f"{dev['nome']} está {fo or 'sem status lido'}: mudanças só em BIG-IP ACTIVE. "
                    "Atualize o status em F5 › Equipamentos ou escolha o ACTIVE do par.", 409)
    nome = str(d.get("nome") or "").strip()[:120]
    if not nome:
        return erro("Preencha o número da mudança / ticket (ex.: CHG0123456).")
    itens = d.get("itens") or []
    try:
        itens = [f5_validar_item(i) for i in itens]
    except ValueError as ex:
        return erro(str(ex))
    with _db_lock, closing(conectar()) as c, c:
        cur = c.execute("INSERT INTO f5_mudancas(device_id, nome, itens, status, criado, criado_por) VALUES(?,?,?,?,?,?)",
                        (dev["id"], nome, json.dumps(itens, ensure_ascii=False), "rascunho", agora(), req.state.usuario["usuario"]))
    auditar(req, "f5", "criou mudança F5", f"#{cur.lastrowid} {nome}", {"device": dev["nome"], "itens": len(itens)})
    return j({"ok": True, "id": cur.lastrowid})


def _f5_mud_get(mid):
    with closing(conectar()) as c:
        r = c.execute("SELECT m.*, d.nome AS device_nome, d.host AS device_host FROM f5_mudancas m "
                      "LEFT JOIN f5_devices d ON d.id=m.device_id WHERE m.id=?", (mid,)).fetchone()
    return _f5_mud(r) if r else None


async def f5_mudanca_ver(req):
    m = _f5_mud_get(req.path_params["id"])
    return j({"ok": True, "mudanca": m, "tipos": F5_TIPOS, "lb": F5_LB}) if m else erro("Mudança não encontrada.", 404)


async def f5_mudanca_salvar(req):
    if (e := exigir_operador(req)):
        return erro(e, 403)
    m = _f5_mud_get(req.path_params["id"])
    if not m:
        return erro("Mudança não encontrada.", 404)
    if m["status"] != "rascunho":
        return erro("Esta mudança já foi aplicada e não pode mais ser editada. Crie uma nova.")
    d = await corpo(req)
    try:
        itens = [f5_validar_item(i) for i in (d.get("itens") or [])]
    except ValueError as ex:
        return erro(str(ex))
    nome = str(d.get("nome") if "nome" in d else m["nome"] or "").strip()[:120]
    if not nome:
        return erro("Preencha o número da mudança / ticket (ex.: CHG0123456).")
    dev_id = m["device_id"]
    if d.get("device_id") and int(d["device_id"]) != m["device_id"]:  # trocou o BIG-IP do rascunho
        dev = f5_device(d["device_id"])
        if not dev:
            return erro("BIG-IP não encontrado.")
        fo = (_f5_status.get(dev["id"]) or {}).get("failover") or ""
        if fo != "ACTIVE":
            return erro(f"{dev['nome']} está {fo or 'sem status lido'}: mudanças só em BIG-IP ACTIVE.", 409)
        dev_id = dev["id"]
    with _db_lock, closing(conectar()) as c, c:
        c.execute("UPDATE f5_mudancas SET itens=?, nome=?, device_id=? WHERE id=?", (json.dumps(itens, ensure_ascii=False), nome, dev_id, m["id"]))
    return j({"ok": True, "itens": itens, "resumos": [f5_resumo_item(i) for i in itens]})


async def f5_mudanca_apagar(req):
    if (e := exigir_operador(req)):
        return erro(e, 403)
    m = _f5_mud_get(req.path_params["id"])
    if not m or m["status"] != "rascunho":
        return erro("Só dá para apagar rascunho.", 400)
    with _db_lock, closing(conectar()) as c, c:
        c.execute("DELETE FROM f5_mudancas WHERE id=?", (m["id"],))
    auditar(req, "f5", "apagou rascunho F5", f"#{m['id']} {m['nome']}")
    return j({"ok": True})


async def f5_validar_rota(req):
    """Valida um item solto (formulário) sem salvar: devolve o normalizado e o resumo."""
    try:
        it = f5_validar_item(await corpo(req))
        return j({"ok": True, "item": it, "resumo": f5_resumo_item(it)})
    except ValueError as ex:
        return erro(str(ex))


async def f5_revisar(req):
    m = _f5_mud_get(req.path_params["id"])
    if not m:
        return erro("Mudança não encontrada.", 404)
    dev = f5_device(m["device_id"])
    tok, _ = await run_in_threadpool(f5_token_do, req, dev, True)
    if not tok:
        return _f5_pedir_login(dev)
    try:
        checks, ops, tmsh, info = await run_in_threadpool(f5_precheck, dev["host"], tok, m["itens"])
    except F5Erro as ex:
        return erro(str(ex), 502)
    return j({"ok": True, "checks": checks, "ops": [{k: o[k] for k in ("acao", "objeto", "detalhe")} for o in ops],
              "tmsh": tmsh, "info": info, "pode_aplicar": m["status"] == "rascunho" and not any(c["nivel"] == "erro" for c in checks)})


async def f5_aplicar(req):
    if (e := exigir_operador(req)):
        return erro(e, 403)
    m = _f5_mud_get(req.path_params["id"])
    if not m:
        return erro("Mudança não encontrada.", 404)
    if m["status"] != "rascunho":
        return erro("Esta mudança já foi aplicada.")
    dev = f5_device(m["device_id"])
    tok, usuario_f5 = f5_token_do(req, dev, False)  # aplicar: SEMPRE com o usuário de quem clica
    if not tok:
        return _f5_pedir_login(dev)
    d = await corpo(req)
    try:
        checks, ops, tmsh, info = await run_in_threadpool(f5_precheck, dev["host"], tok, m["itens"])
    except F5Erro as ex:
        return erro(str(ex), 502)
    if any(c["nivel"] == "erro" for c in checks):
        return j({"ok": False, "erro": "A pré-checagem encontrou problemas. Revise antes de aplicar.", "checks": checks}, 409)
    if info["failover"] != "ACTIVE":
        return j({"ok": False, "erro": f"{info['nome'] or dev['nome']} está {info['failover'] or 'fora do ACTIVE'}: "
                  "mudanças só no BIG-IP ACTIVE. Nada foi aplicado."}, 409)
    t0 = time.time()
    try:
        ok, passos, err = await run_in_threadpool(f5_aplicar_transacao, dev["host"], tok, ops)
    except F5Erro as ex:
        ok, passos, err = False, [], str(ex)
    dur = int((time.time() - t0) * 1000)
    res = {"ok": ok, "passos": passos, "erro": err, "duracao_ms": dur, "tmsh": tmsh, "usuario_f5": usuario_f5}
    with _db_lock, closing(conectar()) as c, c:
        c.execute("UPDATE f5_mudancas SET status=?, aplicado=?, aplicado_por=?, resultado=? WHERE id=?",
                  ("aplicada" if ok else "rascunho", agora(), req.state.usuario["usuario"], json.dumps(res, ensure_ascii=False), m["id"]))
    webhook_enfileirar("f5", "F5: mudança aplicada" if ok else "F5: mudança falhou (nada aplicado)",
                       f"{req.state.usuario['usuario']} {'aplicou' if ok else 'tentou aplicar'} a mudança #{m['id']} {m['nome']} no {dev['nome']}.",
                       "info" if ok else "erro",
                       {"Mudança": f"#{m['id']} {m['nome']}", "BIG-IP": dev["nome"], "Objetos": ", ".join(o["objeto"] for o in ops)[:500],
                        "Usuário": req.state.usuario["usuario"], **({"Erro": str(err)[:300]} if err else {})})
    auditar(req, "f5", "aplicou mudança F5" if ok else "mudança F5 falhou (nada aplicado)", f"#{m['id']} {m['nome']}",
            {"device": dev["nome"], "usuario_f5": usuario_f5, "objetos": [o["objeto"] for o in ops], "duracao_ms": dur,
             **({"erro": err} if err else {})}, resultado="ok" if ok else "falhou")
    return j({**res, "grupos": info.get("grupos", []), "failover": info["failover"]}, 200 if ok else 502)


def _f5_marcar_sync(dev_id, usuario):
    """O config-sync leva tudo o que estava pendente: marca todas as mudanças aplicadas desse BIG-IP ainda sem sync."""
    with _db_lock, closing(conectar()) as c, c:
        c.execute("UPDATE f5_mudancas SET sincronizado=?, sincronizado_por=? WHERE device_id=? AND status='aplicada' AND sincronizado IS NULL",
                  (agora(), usuario, dev_id))


async def f5_sync(req):
    if (e := exigir_operador(req)):
        return erro(e, 403)
    dev = f5_device(req.path_params["id"])
    if not dev:
        return erro("BIG-IP não encontrado.", 404)
    tok, usuario_f5 = f5_token_do(req, dev, False)
    if not tok:
        return _f5_pedir_login(dev)
    grupo = str((await corpo(req)).get("grupo") or "").strip()
    try:
        st = await run_in_threadpool(f5_ler_status, dev["host"], tok)
    except F5Erro as ex:
        return erro(str(ex), 502)
    if st["failover"] == "STANDBY":
        return erro("Por precaução não é possível fazer o Sync de um equipamento em standby por aqui. Use a interface do F5.")
    if st["failover"] != "ACTIVE":
        return erro("O equipamento não está ACTIVE. Sync não realizado.")
    if st.get("sync") != "Changes Pending":
        _f5_status[dev["id"]] = st
        _f5_marcar_sync(dev["id"], req.state.usuario["usuario"])  # nada pendente: o que foi aplicado já está no par
        return j({"ok": True, "nada": True, "msg": f"Não há mudanças pendentes ({st.get('sync')})."})
    if grupo not in st.get("grupos", []):
        return erro("Escolha um device group válido.")
    try:
        await run_in_threadpool(f5_req, dev["host"], "POST", "/mgmt/tm/cm", {"command": "run", "utilCmdArgs": f"config-sync to-group {grupo}"}, tok)
    except F5Erro as ex:
        auditar(req, "f5", "sync F5 falhou", dev["nome"], {"grupo": grupo, "erro": str(ex)}, resultado="falhou")
        return erro(f"Sync falhou: {ex}", 502)
    auditar(req, "f5", "sincronizou F5", dev["nome"], {"grupo": grupo, "usuario_f5": usuario_f5})
    _f5_marcar_sync(dev["id"], req.state.usuario["usuario"])
    try:
        _f5_status[dev["id"]] = await run_in_threadpool(f5_ler_status, dev["host"], tok)
    except F5Erro:
        pass
    return j({"ok": True, "msg": f"config-sync to-group {grupo} enviado.", "status": _f5_status.get(dev["id"])})


async def f5_planilha_modelo(req):
    tipo = req.query_params.get("tipo", "vip_pool")
    if tipo not in F5_PLANILHAS:
        return erro("Tipo inválido.")
    return Response(f5_modelo_xlsx(tipo), media_type="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet",
                    headers={"Content-Disposition": f'attachment; filename="modelo-f5-{tipo}.xlsx"'})


async def f5_planilha_ler(req):
    if (e := exigir_operador(req)):
        return erro(e, 403)
    tipo = req.query_params.get("tipo", "vip_pool")
    if tipo not in F5_PLANILHAS:
        return erro("Tipo inválido.")
    conteudo = await req.body()
    if len(conteudo) > 5 * 1024 * 1024:
        return erro("Planilha grande demais (máx. 5 MB).")
    try:
        itens, linhas = await run_in_threadpool(f5_ler_planilha, conteudo, tipo)
    except ValueError as ex:
        return erro(str(ex))
    except Exception as ex:
        return erro(f"Não consegui ler a planilha: {type(ex).__name__}. É um .xlsx?")
    return j({"ok": True, "itens": itens, "resumos": [f5_resumo_item(i) for i in itens], "linhas": linhas})


def parametros_servidor():
    """Parâmetros do uvicorn (usado aqui e pelo iniciar.py da versão portátil)."""
    p = dict(host=os.environ.get("PHANTOM_HOST", "0.0.0.0"), port=PORTA, log_level="warning", proxy_headers=False)
    if TLS_ATIVO:
        p.update(ssl_certfile=str(TLS_CERT), ssl_keyfile=str(TLS_KEY))
    return p


# ---------------------------------------------------------------- Módulo DNS (registros A e CNAME no DNS do Windows)
# Lógica trazida da antiga api-tech-dns-domain (FastAPI + PowerShell), agora dentro do Phantom e sem fila de aprovação:
# o Phantom roda os comandos do módulo DnsServer do PowerShell direto no servidor DNS (Windows Server).
#   · Phantom no Windows (iniciar.py): powershell.exe local + Invoke-Command -ComputerName <servidor> (igual ao código antigo).
#   · Phantom no Linux/Docker: WinRM direto no servidor (pacote pywinrm), sem precisar de PowerShell local.
# Melhorias sobre o código antigo: alterar não apaga antes de garantir o novo (A: cria o novo e depois tira o antigo;
# CNAME: se falhar, volta o antigo); criar vários IPs desfaz o que já criou se um falhar; a senha não vai na linha de
# comando; nome que já é CNAME não recebe registro A; zonas automáticas do Windows ficam fora da lista.
# Servidores DNS: cadastrados na própria tela (só admin). Conta de serviço no .env:
#   DNS_USUARIO=DOMINIO\conta   DNS_SENHA=...   (também aceita DNS_USER / DNS_PASSWORD do projeto antigo)
#   PHANTOM_DNS_MODO=powershell|winrm   (padrão: powershell no Windows, winrm no Linux)
#   PHANTOM_DNS_WINRM_HTTPS=1 (porta 5986) · PHANTOM_DNS_WINRM_TRANSPORTE=ntlm|kerberos|credssp (padrão ntlm)
import shutil  # noqa: E402
import subprocess  # noqa: E402

DNS_TIMEOUT = 90
DNS_NOME_RE = re.compile(r"(@|\*|[A-Za-z0-9_*][A-Za-z0-9_\-]{0,62})(\.[A-Za-z0-9_][A-Za-z0-9_\-]{0,62})*")
DNS_FQDN_RE = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_\-]{0,62}(\.[A-Za-z0-9_][A-Za-z0-9_\-]{0,62})+\.?")
DNS_ZONA_RE = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_\-]{0,62}(\.[A-Za-z0-9_][A-Za-z0-9_\-]{0,62})*")
DNS_SRV_NOME_RE = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_.\-]{0,99}")
DNS_HOST_RE = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_.\-]{0,252}")
DNS_ZONAS_AUTO = {"trustanchors", "0.in-addr.arpa", "127.in-addr.arpa", "255.in-addr.arpa"}


class DnsErro(Exception):
    def __init__(self, msg, status=502):
        super().__init__(msg)
        self.status = status


def dns_conta():
    u = (os.environ.get("DNS_USUARIO") or os.environ.get("DNS_USER") or "").strip()
    p = os.environ.get("DNS_SENHA") or os.environ.get("DNS_PASSWORD") or ""
    return (u, p) if u and p else (None, None)


def dns_modo():
    m = os.environ.get("PHANTOM_DNS_MODO", "").strip().lower()
    if m in ("powershell", "winrm"):
        return m
    return "powershell" if os.name == "nt" and shutil.which("powershell.exe") else "winrm"


def dns_q(v):  # aspas simples do PowerShell (como o _ps_quote do código antigo)
    return "'" + str(v).replace("'", "''") + "'"


def dns_script_remoto(corpo_ps):
    """Roda no servidor DNS. Sucesso: última linha = JSON. Erro: {"__erro": msg} (não depende do código de saída)."""
    return ("$ErrorActionPreference = 'Stop'\n$ProgressPreference = 'SilentlyContinue'\n"
            "try {\n    Import-Module DnsServer -ErrorAction Stop\n"
            + "\n".join("    " + l for l in corpo_ps.strip().splitlines()) +
            "\n} catch {\n    [pscustomobject]@{ __erro = $_.Exception.Message } | ConvertTo-Json -Compress\n}\n")


def dns_saida(txt):
    linhas = [l.strip() for l in (txt or "").splitlines() if l.strip()]
    for l in reversed(linhas):
        if l[:1] in "[{":
            try:
                d = json.loads(l)
            except ValueError:
                continue
            if isinstance(d, dict) and "__erro" in d:
                m = str(d["__erro"])
                for x, y in ((" ja ", " já "), ("nao ", "não "), (" e um CNAME", " é um CNAME"), ("Nao ", "Não "), ("(o destino", "(o destino")):
                    m = m.replace(x, y)
                raise DnsErro(dns_traduz(m))
            return d
    raise DnsErro("O servidor DNS não devolveu resposta válida. " + (" ".join(linhas)[-300:] if linhas else ""))


def dns_traduz(m):
    t = m.lower()
    if "invalidcredentials" in t or "credentials were rejected" in t:
        return ("O servidor DNS recusou o usuário ou a senha (DNS_USUARIO / DNS_SENHA). Use o formato SERVIDOR\\usuario para conta local "
                "ou DOMINIO\\usuario se o servidor estiver no domínio (controlador de domínio não tem conta local).")
    if "access is denied" in t or "acesso negado" in t or "401" in t and "winrm" in t:
        return "Acesso negado no servidor DNS: confira a conta de serviço (DNS_USUARIO / DNS_SENHA) e se ela é DnsAdmins. " + m[:200]
    if "was not loaded" in t or "no valid module file" in t:
        return "O módulo DnsServer não existe nesse servidor (ele precisa ter a função DNS Server). " + m[:200]
    if "failed to get the zone information" in t or "zone does not exist" in t or "zone was not found" in t:
        return "Zona não encontrada no servidor DNS. " + m[:200]
    if "winrm" in t or "wsman" in t or "cannot connect" in t or "trustedhosts" in t:
        return "Não consegui falar com o servidor DNS pelo WinRM (porta 5985). Confira se o WinRM está ligado (Enable-PSRemoting) e o firewall. " + m[:200]
    return m[:600]


def dns_rodar(host, corpo_ps):
    """Executa no servidor DNS e devolve o JSON. Nunca põe a senha na linha de comando."""
    remoto = dns_script_remoto(corpo_ps)
    u, p = dns_conta()
    if dns_modo() == "powershell":
        local = ("$ErrorActionPreference = 'Stop'\n[Console]::OutputEncoding = [System.Text.Encoding]::UTF8\n"
                 "try {\n  $p = @{ ComputerName = " + dns_q(host) + "; ErrorAction = 'Stop'; ScriptBlock = [scriptblock]::Create($env:PHANTOM_DNS_SCRIPT) }\n"
                 "  if ($env:PHANTOM_DNS_U) { $p.Credential = New-Object System.Management.Automation.PSCredential($env:PHANTOM_DNS_U, "
                 "(ConvertTo-SecureString $env:PHANTOM_DNS_P -AsPlainText -Force)) }\n"
                 "  Invoke-Command @p\n} catch {\n  [pscustomobject]@{ __erro = $_.Exception.Message } | ConvertTo-Json -Compress\n}\n")
        env = {**os.environ, "PHANTOM_DNS_SCRIPT": remoto, "PHANTOM_DNS_U": u or "", "PHANTOM_DNS_P": p or ""}
        enc = base64.b64encode(local.encode("utf-16-le")).decode()
        try:
            r = subprocess.run(["powershell.exe", "-NoProfile", "-NonInteractive", "-EncodedCommand", enc], capture_output=True,
                               text=True, encoding="utf-8", errors="replace", timeout=DNS_TIMEOUT, env=env)
        except FileNotFoundError:
            raise DnsErro("powershell.exe não encontrado. Use PHANTOM_DNS_MODO=winrm no .env.")
        except subprocess.TimeoutExpired:
            raise DnsErro(f"O servidor DNS {host} não respondeu em {DNS_TIMEOUT} s.")
        return dns_saida(r.stdout + ("\n" + r.stderr if not r.stdout.strip() else ""))
    if not u:
        raise DnsErro("Falta a conta de serviço do DNS: preencha DNS_USUARIO e DNS_SENHA no .env e reinicie o Phantom.", 503)
    try:
        import winrm  # pywinrm
    except ImportError:
        raise DnsErro("Falta o pacote pywinrm (refaça a imagem do Phantom com o requirements.txt novo).", 503)
    https = os.environ.get("PHANTOM_DNS_WINRM_HTTPS", "0").strip().lower() in ("1", "sim", "true", "on")
    url = f"{'https' if https else 'http'}://{host}:{5986 if https else 5985}/wsman"
    try:
        s = winrm.Session(url, auth=(u, p), transport=os.environ.get("PHANTOM_DNS_WINRM_TRANSPORTE", "ntlm").strip() or "ntlm",
                          server_cert_validation="ignore" if os.environ.get("PHANTOM_DNS_TLS_VERIFICAR", "1") in ("0", "false") else "validate",
                          read_timeout_sec=DNS_TIMEOUT + 10, operation_timeout_sec=DNS_TIMEOUT)
        r = s.run_ps(remoto)
    except Exception as ex:
        raise DnsErro(dns_traduz(f"WinRM: {type(ex).__name__}: {ex}"))
    return dns_saida(r.std_out.decode("utf-8", "replace") + "\n" + r.std_err.decode("utf-8", "replace"))


# ---------- scripts (corpo que roda dentro do servidor DNS)
def ps_zonas():
    return ("$z = @(Get-DnsServerZone | Select-Object @{N='zone_name';E={$_.ZoneName}}, @{N='zone_type';E={[string]$_.ZoneType}},\n"
            "  @{N='is_reverse_lookup';E={[bool]$_.IsReverseLookupZone}}, @{N='is_ds_integrated';E={[bool]$_.IsDsIntegrated}},\n"
            "  @{N='is_auto';E={[bool]$_.IsAutoCreated}})\nConvertTo-Json -InputObject $z -Depth 4 -Compress")


def ps_registros(zona, limite=0):
    # limite > 0: para no N-ésimo registro (Select-Object -First interrompe a leitura da zona), para a tela abrir rápido
    corte = f" | Select-Object -First {int(limite)}" if limite else ""
    return ("$r = @(Get-DnsServerResourceRecord -ZoneName " + dns_q(zona) + corte + " | Select-Object @{N='name';E={$_.HostName}},\n"
            "  @{N='type';E={[string]$_.RecordType}}, @{N='ttl';E={$_.TimeToLive.ToString()}}, @{N='value';E={ $d = $_.RecordData\n"
            "    switch ([string]$_.RecordType) {\n"
            "      'A' { $d.IPv4Address.IPAddressToString } 'AAAA' { $d.IPv6Address.IPAddressToString }\n"
            "      'CNAME' { $d.HostNameAlias } 'NS' { $d.NameServer } 'PTR' { $d.PtrDomainName }\n"
            "      'MX' { \"$($d.Preference) $($d.MailExchange)\" } 'SRV' { \"$($d.Priority) $($d.Weight) $($d.Port) $($d.DomainName)\" }\n"
            "      'TXT' { ($d.DescriptiveText -join ' ') } 'SOA' { \"$($d.PrimaryServer) $($d.ResponsiblePerson) $($d.SerialNumber)\" }\n"
            "      default { [string]$d } } }})\nConvertTo-Json -InputObject $r -Depth 4 -Compress")


def _ps_existentes(zona, nome):
    return f"$z = {dns_q(zona)}; $n = {dns_q(nome)}\n$ex = @(Get-DnsServerResourceRecord -ZoneName $z -Name $n -ErrorAction SilentlyContinue)\n"


def ps_criar_a(zona, nome, ips):
    lista = ", ".join(dns_q(x) for x in ips)
    return (_ps_existentes(zona, nome) +
            "if (@($ex | Where-Object { $_.RecordType -eq 'CNAME' }).Count) { throw \"O nome ja e um CNAME. Remova o CNAME antes de criar um registro A.\" }\n"
            f"$ips = @({lista})\n"
            "foreach ($ip in $ips) { if (@($ex | Where-Object { $_.RecordType -eq 'A' -and $_.RecordData.IPv4Address.IPAddressToString -eq $ip }).Count) { throw \"O nome ja aponta para $ip.\" } }\n"
            "$feitos = @()\n"
            "try { foreach ($ip in $ips) { Add-DnsServerResourceRecordA -ZoneName $z -Name $n -IPv4Address $ip -ErrorAction Stop | Out-Null; $feitos += $ip } }\n"
            "catch { $e = $_.Exception.Message\n"
            "  foreach ($ip in $feitos) { Get-DnsServerResourceRecord -ZoneName $z -Name $n -RRType A -ErrorAction SilentlyContinue | "
            "Where-Object { $_.RecordData.IPv4Address.IPAddressToString -eq $ip } | Remove-DnsServerResourceRecord -ZoneName $z -Force -ErrorAction SilentlyContinue }\n"
            "  throw \"Nada foi criado (desfeito): $e\" }\n"
            "[pscustomobject]@{ ok = $true; criados = $feitos.Count } | ConvertTo-Json -Compress")


def ps_criar_cname(zona, nome, alvo):
    return (_ps_existentes(zona, nome) +
            "if ($ex.Count) { $t = ($ex | Select-Object -ExpandProperty RecordType -Unique) -join ', '; throw \"O nome ja tem registros ($t). Um CNAME nao pode dividir o nome com outro registro.\" }\n"
            f"Add-DnsServerResourceRecordCName -ZoneName $z -Name $n -HostNameAlias {dns_q(alvo)} -ErrorAction Stop | Out-Null\n"
            "[pscustomobject]@{ ok = $true } | ConvertTo-Json -Compress")


def _ps_filtro(tipo, valor):
    if tipo == "A":
        return f"$_.RecordType -eq 'A' -and $_.RecordData.IPv4Address.IPAddressToString -eq {dns_q(valor)}"
    return f"$_.RecordType -eq 'CNAME' -and $_.RecordData.HostNameAlias.TrimEnd('.') -eq {dns_q(valor.rstrip('.'))}"


def ps_remover(zona, nome, tipo, valor):
    return (_ps_existentes(zona, nome) +
            f"$alvo = @($ex | Where-Object {{ {_ps_filtro(tipo, valor)} }})\n"
            "if (-not $alvo.Count) { throw 'Registro nao encontrado (pode ja ter sido alterado ou removido).' }\n"
            "$alvo | Remove-DnsServerResourceRecord -ZoneName $z -Force -ErrorAction Stop\n"
            "[pscustomobject]@{ ok = $true; removidos = $alvo.Count } | ConvertTo-Json -Compress")


def ps_alterar(zona, nome, tipo, atual, novo):
    base = (_ps_existentes(zona, nome) + f"$velho = @($ex | Where-Object {{ {_ps_filtro(tipo, atual)} }})\n"
            "if (-not $velho.Count) { throw 'Registro nao encontrado (pode ja ter sido alterado ou removido).' }\n")
    if tipo == "A":  # cria o novo primeiro: se falhar, o antigo continua lá
        return (base + f"if (@($ex | Where-Object {{ {_ps_filtro('A', novo)} }}).Count) {{ throw 'O nome ja aponta para o novo IP.' }}\n"
                f"Add-DnsServerResourceRecordA -ZoneName $z -Name $n -IPv4Address {dns_q(novo)} -ErrorAction Stop | Out-Null\n"
                "$velho | Remove-DnsServerResourceRecord -ZoneName $z -Force -ErrorAction Stop\n"
                "[pscustomobject]@{ ok = $true } | ConvertTo-Json -Compress")
    return (base + "$antigo = $velho[0].RecordData.HostNameAlias\n"  # CNAME não convive com outro: tira, cria; se falhar, volta o antigo
            "$velho | Remove-DnsServerResourceRecord -ZoneName $z -Force -ErrorAction Stop\n"
            f"try {{ Add-DnsServerResourceRecordCName -ZoneName $z -Name $n -HostNameAlias {dns_q(novo)} -ErrorAction Stop | Out-Null }}\n"
            "catch { $e = $_.Exception.Message; Add-DnsServerResourceRecordCName -ZoneName $z -Name $n -HostNameAlias $antigo -ErrorAction SilentlyContinue | Out-Null\n"
            "  throw \"Nao alterado (o destino antigo foi mantido): $e\" }\n"
            "[pscustomobject]@{ ok = $true } | ConvertTo-Json -Compress")


def ps_painel():  # lê todas as zonas uma vez e já devolve os números prontos (pouco dado pela rede)
    return r"""$res = @()
$zs = @(Get-DnsServerZone | Where-Object { -not $_.IsAutoCreated -and $_.ZoneName -ne 'TrustAnchors' })
foreach ($z in $zs) {
  $sw = [System.Diagnostics.Stopwatch]::StartNew()
  $r = @(Get-DnsServerResourceRecord -ZoneName $z.ZoneName -ErrorAction SilentlyContinue)
  $ms = [int]$sw.ElapsedMilliseconds
  $tipos = @{}; $todos = @{}; $aPorNome = @{}; $faixas = @{}; $ipNomes = @{}; $cn = New-Object System.Collections.ArrayList
  foreach ($x in $r) {
    $t = [string]$x.RecordType; $tipos[$t] = 1 + [int]$tipos[$t]
    $h = ([string]$x.HostName).ToLower(); $todos[$h] = 1
    if ($t -eq 'A') {
      $ip = $x.RecordData.IPv4Address.IPAddressToString
      $aPorNome[$h] = 1 + [int]$aPorNome[$h]; $ipNomes[$ip] = 1 + [int]$ipNomes[$ip]
      $f = $ip.Substring(0, $ip.LastIndexOf('.')) + '.0/24'; $faixas[$f] = 1 + [int]$faixas[$f]
    } elseif ($t -eq 'CNAME') { [void]$cn.Add(@($h, [string]$x.RecordData.HostNameAlias)) }
  }
  $zl = $z.ZoneName.ToLower(); $orf = New-Object System.Collections.ArrayList
  foreach ($c in $cn) {
    $alvo = $c[1].TrimEnd('.').ToLower()
    if ($alvo.EndsWith('.' + $zl)) { $rel = $alvo.Substring(0, $alvo.Length - $zl.Length - 1); if (-not $todos.ContainsKey($rel)) { [void]$orf.Add($c[0] + ' -> ' + $c[1]) } }
  }
  $res += [pscustomobject]@{ zona = $z.ZoneName; reversa = [bool]$z.IsReverseLookupZone; ad = [bool]$z.IsDsIntegrated; ms = $ms; total = $r.Count
    tipos = $tipos; orfaos = $orf.Count; orfaos_ex = @($orf | Select-Object -First 8)
    multi_a = @($aPorNome.Values | Where-Object { $_ -gt 1 }).Count; ip_compart = @($ipNomes.Values | Where-Object { $_ -gt 1 }).Count
    faixas = @($faixas.GetEnumerator() | Sort-Object Value -Descending | Select-Object -First 500 | ForEach-Object { [pscustomobject]@{ f = $_.Key; n = $_.Value } }) }
}
ConvertTo-Json -InputObject @($res) -Depth 5 -Compress"""


DNS_PAINEL_CACHE = {}  # id do servidor -> {"quando", "ms", "zonas"}


async def dns_painel(req):
    q = req.query_params
    dias = 30 if q.get("dias") == "30" else 7
    try:
        srv = dns_servidor(q.get("server"))
    except ValueError as ex:
        return erro(str(ex))
    c = DNS_PAINEL_CACHE.get(srv["id"])
    erro_srv = None
    if q.get("atualizar") == "1" or not c or time.time() - c["t"] > 300:
        t0 = time.time()
        try:
            zs = dns_lista_lst(await run_in_threadpool(uma_vez, "dnsp:" + srv["host"].lower(), lambda: dns_rodar(srv["host"], ps_painel())))
            c = DNS_PAINEL_CACHE[srv["id"]] = {"t": time.time(), "quando": agora(), "ms": int((time.time() - t0) * 1000), "zonas": zs}
        except DnsErro as ex:
            erro_srv = str(ex)
    zs = (c or {}).get("zonas", [])
    tipos, faixas = {}, {}
    for z in zs:
        for k, v in (z.get("tipos") or {}).items():
            tipos[k] = tipos.get(k, 0) + int(v or 0)
        for f in z.get("faixas") or []:
            faixas[f["f"]] = faixas.get(f["f"], 0) + int(f["n"])
    # alterações feitas pelo Phantom (auditoria) neste servidor
    hoje = agora_sp().date()
    rot = [(hoje - timedelta(days=i)).isoformat() for i in range(dias - 1, -1, -1)]
    with closing(conectar()) as cx:
        rs = [dict(r) for r in cx.execute("SELECT quando, usuario, acao, alvo, detalhe, resultado FROM auditoria WHERE categoria='dns' "
                                          "AND acao LIKE '% registro DNS' AND quando >= ? ORDER BY id DESC", (rot[0],))]
    serie = {k: [0] * dias for k in ("criou", "alterou", "removeu")}
    quem, zonas_alt, falhas, ult = {}, {}, 0, []
    for r in rs:
        try:
            d = json.loads(r["detalhe"] or "{}")
        except ValueError:
            d = {}
        if d.get("servidor") and d["servidor"] != srv["nome"]:
            continue
        if r["resultado"] != "ok":
            falhas += 1
        else:
            k = r["acao"].split(" ")[0]
            if k in serie and r["quando"][:10] in rot:
                serie[k][rot.index(r["quando"][:10])] += 1
            quem[r["usuario"]] = quem.get(r["usuario"], 0) + 1
            if d.get("zona"):
                zonas_alt[d["zona"]] = zonas_alt.get(d["zona"], 0) + 1
        if len(ult) < 8:
            ult.append({"quando": r["quando"], "usuario": r["usuario"], "acao": r["acao"], "alvo": r["alvo"], "ok": r["resultado"] == "ok",
                        "tipo": d.get("tipo", ""), "antes": d.get("antes", ""), "depois": d.get("depois", ""), "ticket": d.get("ticket", "")})
    top = lambda dd, n=8: [{"nome": k, "n": v} for k, v in sorted(dd.items(), key=lambda x: -x[1])[:n]]
    return j({"ok": True, "servidor": srv, "dias": dias, "rotulos": rot, "erro_servidor": erro_srv,
              "lido": (c or {}).get("quando"), "leitura_ms": (c or {}).get("ms"), "zonas": zs, "tipos": tipos,
              "faixas": top(faixas, 3000), "faixas_total": len(faixas), "serie": serie, "falhas": falhas, "top_quem": top(quem, 500),
              "top_zonas": top(zonas_alt, 500), "ultimas": ult})


# ---------- Statistics: contadores do DNS do Windows (Get-DnsServerStatistics), sem debug/log analítico
# A cada PHANTOM_DNS_STATS_MIN minutos (padrão 5; 0 desliga) o Phantom lê os contadores do servidor e de cada zona.
# Os contadores do Windows são acumulados desde que o serviço DNS subiu: guardo a última leitura e somo a DIFERENÇA
# num cubo por hora (dns_stats_hora). Se o contador diminuiu (serviço reiniciou), a leitura nova inteira é a diferença.
DNS_STATS_MIN = int(os.environ.get("PHANTOM_DNS_STATS_MIN", "5") or 0)
DNS_STATS_DIAS = 90


def ps_stats():
    return r"""function Plano($v) { $h = @{}
  if ($v -eq $null) { return $h }
  $props = if ($v -is [Microsoft.Management.Infrastructure.CimInstance]) { $v.CimInstanceProperties } else { $v.PSObject.Properties }
  foreach ($p in $props) { $x = $p.Value
    if ($x -is [datetime]) { $h[$p.Name] = $x.ToString('s') } elseif ($x -is [ValueType]) { $h[$p.Name] = [string]$x } }
  return $h }
$st = Get-DnsServerStatistics
$srv = @{}
foreach ($n in 'TimeStatistics','QueryStatistics','Query2Statistics','ErrorStatistics','RecursionStatistics','CacheStatistics','UpdateStatistics','WinsStatistics','DnssecStatistics') {
  try { $srv[$n] = Plano $st.$n } catch {} }
$zonas = @()
foreach ($z in @(Get-DnsServerZone | Where-Object { -not $_.IsAutoCreated -and $_.ZoneName -ne 'TrustAnchors' })) {
  try { $zs = Get-DnsServerStatistics -ZoneName $z.ZoneName -ErrorAction Stop
    $zonas += [pscustomobject]@{ zona = $z.ZoneName; reversa = [bool]$z.IsReverseLookupZone; consultas = @($zs.ZoneQueryStatistics | ForEach-Object { Plano $_ }) }
  } catch { $zonas += [pscustomobject]@{ zona = $z.ZoneName; reversa = [bool]$z.IsReverseLookupZone; erro = $_.Exception.Message } } }
ConvertTo-Json -InputObject ([pscustomobject]@{ servidor = $srv; zonas = $zonas }) -Depth 6 -Compress"""


def _num(v):
    try:
        return int(float(v))
    except (TypeError, ValueError):
        return None


def dns_stats_metricas(d):
    """Leitura crua do Windows -> {metrica: contador acumulado}. Nomes tolerantes (a classe CIM varia por versão)."""
    S = {k.lower(): {kk.lower(): vv for kk, vv in (v or {}).items()} for k, v in (d.get("servidor") or {}).items()}
    m = {}
    def pega(sec, *nomes):
        for n in nomes:
            v = _num(S.get(sec, {}).get(n.lower()))
            if v is not None:
                return v
        return None
    q, q2, e = "querystatistics", "query2statistics", "errorstatistics"
    for chave, val in (("total", pega(q2, "TotalQueries", "TotalQueried", "Total") or pega(q, "TotalQueries") or ((pega(q, "UdpQueries") or 0) + (pega(q, "TcpQueries") or 0))), ("udp", pega(q, "UdpQueries")),
                       ("tcp", pega(q, "TcpQueries")), ("respostas", pega(q, "UdpResponses")),
                       ("recursao", pega("recursionstatistics", "QueriesRecursed", "Sends")),
                       ("erro:nxdomain", pega(e, "NxDomain", "NameError")), ("erro:servfail", pega(e, "ServFail", "ServerFailure")),
                       ("erro:recusada", pega(e, "Refused")), ("erro:formato", pega(e, "FormError"))):
        if val is not None:
            m[chave] = val
    for k, v in S.get(q2, {}).items():  # TypeA, TypeAaaa, TypeMx...
        if k.startswith("type") and _num(v) is not None:
            m["tipo:" + k[4:].upper()] = _num(v)
    for z in d.get("zonas") or []:
        if z.get("erro"):
            continue
        rec = fal = nx = 0
        for c in z.get("consultas") or []:
            c = {k.lower(): v for k, v in c.items()}
            rec += _num(c.get("queriesreceived")) or 0
            fal += _num(c.get("queriesfailure")) or 0
            nx += _num(c.get("queriesnameerror")) or 0
        m[f"zona:{z['zona']}:recebidas"], m[f"zona:{z['zona']}:falhas"], m[f"zona:{z['zona']}:nxdomain"] = rec, fal, nx
    return m


def dns_stats_coletar(srv):
    d = dns_rodar(srv["host"], ps_stats())
    if not isinstance(d, dict):
        raise DnsErro("Resposta inesperada das estatísticas.")
    atual = dns_stats_metricas(d)
    inicio = ((d.get("servidor") or {}).get("TimeStatistics") or {}).get("ServerStartTime", "")
    agora_dt = datetime.now(FUSO)
    hora = agora_dt.strftime("%Y-%m-%d %H")
    with _db_lock, closing(conectar()) as c, c:
        r = c.execute("SELECT dados FROM dns_stats_ultimo WHERE servidor=?", (srv["id"],)).fetchone()
        ant = json.loads(r["dados"]) if r else None
        reiniciou = bool(ant and ant.get("_inicio") and inicio and ant["_inicio"] != inicio)
        if ant:  # primeira leitura só marca o ponto de partida
            for k, v in atual.items():
                a = ant.get(k)
                dlt = v if (a is None or reiniciou or v < a) else v - a
                if dlt > 0:
                    c.execute("INSERT INTO dns_stats_hora(servidor, hora, metrica, valor) VALUES(?,?,?,?) "
                              "ON CONFLICT(servidor, hora, metrica) DO UPDATE SET valor = valor + excluded.valor", (srv["id"], hora, k, dlt))
        c.execute("INSERT OR REPLACE INTO dns_stats_ultimo(servidor, quando, dados) VALUES(?,?,?)",
                  (srv["id"], agora_dt.strftime("%Y-%m-%d %H:%M:%S"), json.dumps({**atual, "_inicio": inicio, "_cru": d.get("servidor")})))
        c.execute("DELETE FROM dns_stats_hora WHERE hora < ?", ((agora_dt - timedelta(days=DNS_STATS_DIAS)).strftime("%Y-%m-%d %H"),))
    return atual


DNS_STATS_ERRO = {}  # id do servidor -> (quando, mensagem) da última falha de coleta


def agendador_dns_stats():
    if DNS_STATS_MIN <= 0:
        batida("dns-stats", "desligado (PHANTOM_DNS_STATS_MIN=0)")
        _batidas["dns-stats"]["off"] = True
        return
    batida("dns-stats")
    time.sleep(45)
    while True:
        batida("dns-stats")
        for srv in dns_servidores():
            try:
                dns_stats_coletar(srv)
                DNS_STATS_ERRO.pop(srv["id"], None)
            except Exception as ex:
                DNS_STATS_ERRO[srv["id"]] = (agora(), str(ex)[:300])
        time.sleep(DNS_STATS_MIN * 60)


async def dns_statistics(req):
    q = req.query_params
    dias = {"1": 1, "7": 7, "30": 30}.get(q.get("dias"), 1)
    try:
        srv = dns_servidor(q.get("server"))
    except ValueError as ex:
        return erro(str(ex))
    if q.get("coletar") == "1":
        try:
            await run_in_threadpool(uma_vez, "dnss:" + srv["host"].lower(), lambda: dns_stats_coletar(srv), 30)
            DNS_STATS_ERRO.pop(srv["id"], None)
        except DnsErro as ex:
            DNS_STATS_ERRO[srv["id"]] = (agora(), str(ex))
    agora_dt = datetime.now(FUSO)
    if dias == 1:
        ini = agora_dt - timedelta(hours=23)
        rot = [(ini + timedelta(hours=h)).strftime("%Y-%m-%d %H") for h in range(24)]
        chave = lambda hora: hora
    else:
        rot = [(agora_dt - timedelta(days=i)).strftime("%Y-%m-%d") for i in range(dias - 1, -1, -1)]
        chave = lambda hora: hora[:10]
    with closing(conectar()) as c:
        rs = c.execute("SELECT hora, metrica, valor FROM dns_stats_hora WHERE servidor=? AND hora >= ?", (srv["id"], rot[0][:13] if dias == 1 else rot[0])).fetchall()
        u = c.execute("SELECT quando, dados FROM dns_stats_ultimo WHERE servidor=?", (srv["id"],)).fetchone()
        prim = c.execute("SELECT MIN(hora) FROM dns_stats_hora WHERE servidor=?", (srv["id"],)).fetchone()[0]
    pos = {k: i for i, k in enumerate(rot)}
    serie, soma = {}, {}
    for hora, met, val in rs:
        k = chave(hora)
        if k not in pos:
            continue
        soma[met] = soma.get(met, 0) + val
        if met in ("total", "erro:nxdomain", "erro:servfail", "erro:recusada", "recursao"):
            serie.setdefault(met, [0] * len(rot))[pos[k]] += val
    tipos = sorted(([k[5:], v] for k, v in soma.items() if k.startswith("tipo:") and v), key=lambda x: -x[1])
    zonas = {}
    for k, v in soma.items():
        if k.startswith("zona:"):
            z, t = k[5:k.rindex(":")], k.rsplit(":", 1)[1]
            zonas.setdefault(z, {"zona": z, "recebidas": 0, "falhas": 0, "nxdomain": 0})[t] = v
    ult = json.loads(u["dados"]) if u else {}
    desde = {k: v for k, v in ult.items() if not k.startswith("_") and not k.startswith("zona:")}
    return j({"ok": True, "servidor": srv, "dias": dias, "rotulos": rot, "serie": serie, "soma": soma, "tipos": tipos,
              "zonas": sorted(zonas.values(), key=lambda x: -x["recebidas"]), "intervalo_min": DNS_STATS_MIN,
              "ultima_coleta": u["quando"] if u else None, "servico_desde": ult.get("_inicio", ""), "acumulado": desde,
              "coletando_desde": prim, "erro": (DNS_STATS_ERRO.get(srv["id"]) or [None, None])[1]})


# ---------- servidores (cadastro na tela)
def dns_servidores():
    with closing(conectar()) as c:
        return [dict(r) for r in c.execute("SELECT id, nome, host FROM dns_servidores ORDER BY nome COLLATE NOCASE")]


def dns_servidor(sid):
    try:
        sid = int(sid)
    except (TypeError, ValueError):
        srv = dns_servidores()
        if not srv:
            raise ValueError("Cadastre um servidor DNS primeiro.")
        return srv[0]
    s = next((x for x in dns_servidores() if x["id"] == sid), None)
    if not s:
        raise ValueError("Servidor DNS não encontrado.")
    return s


def dns_zona(z):
    z = str(z or "").strip().rstrip(".")
    if not DNS_ZONA_RE.fullmatch(z):
        raise ValueError("Zona inválida.")
    return z


def dns_ip(ip):
    ip = str(ip or "").strip()
    try:
        if ipaddress.ip_address(ip).version != 4:
            raise ValueError
    except ValueError:
        raise ValueError(f"IP inválido: {ip or '(vazio)'} (use IPv4, ex.: 10.20.4.30).")
    return ip


def dns_lista_lst(d):
    return d if isinstance(d, list) else [d] if isinstance(d, dict) else []


async def dns_info(req):
    u, _ = dns_conta()
    modo = dns_modo()
    return j({"ok": True, "servidores": dns_servidores(), "modo": modo, "conta": bool(u),
              "pronto": bool(u) or modo == "powershell"})


async def dns_servidor_criar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    nome, host = str(d.get("nome") or "").strip(), str(d.get("host") or "").strip()
    if not DNS_SRV_NOME_RE.fullmatch(nome):
        return erro("Nome inválido (ex.: ACME01).")
    if not DNS_HOST_RE.fullmatch(host):
        return erro("IP ou hostname inválido (ex.: 192.168.68.66).")
    try:
        with _db_lock, closing(conectar()) as c, c:
            c.execute("INSERT INTO dns_servidores(nome, host, criado) VALUES(?,?,?)", (nome, host, agora()))
    except sqlite3.IntegrityError:
        return erro("Já existe um servidor com esse nome.", 409)
    auditar(req, "dns", "cadastrou servidor DNS", nome, {"host": host})
    return j({"ok": True})


async def dns_servidor_editar(req):
    """Troca o nome (como aparece no Phantom) e/ou o IP do servidor. O histórico e a Statistics seguem pelo id."""
    if (m := so_admin(req)):
        return erro(m, 403)
    sid = req.path_params["id"]
    d = await corpo(req)
    nome, host = str(d.get("nome") or "").strip(), str(d.get("host") or "").strip()
    if not DNS_SRV_NOME_RE.fullmatch(nome):
        return erro("Nome inválido (ex.: ACME01).")
    if not DNS_HOST_RE.fullmatch(host):
        return erro("IP ou hostname inválido (ex.: 192.168.68.66).")
    try:
        with _db_lock, closing(conectar()) as c, c:
            r = c.execute("SELECT * FROM dns_servidores WHERE id=?", (sid,)).fetchone()
            if not r:
                return erro("Servidor não encontrado.", 404)
            c.execute("UPDATE dns_servidores SET nome=?, host=? WHERE id=?", (nome, host, sid))
    except sqlite3.IntegrityError:
        return erro("Já existe um servidor com esse nome.", 409)
    DNS_PAINEL_CACHE.pop(sid, None)
    auditar(req, "dns", "editou servidor DNS", nome, {"antes": f"{r['nome']} ({r['host']})", "depois": f"{nome} ({host})"})
    return j({"ok": True})


async def dns_servidor_apagar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    sid = req.path_params["id"]
    with _db_lock, closing(conectar()) as c, c:
        r = c.execute("SELECT * FROM dns_servidores WHERE id=?", (sid,)).fetchone()
        c.execute("DELETE FROM dns_servidores WHERE id=?", (sid,))
    if r:
        auditar(req, "dns", "removeu servidor DNS", r["nome"], {"host": r["host"]})
    return j({"ok": True})


async def dns_servidor_testar(req):
    try:
        s = dns_servidor(req.path_params["id"])
        t0 = time.time()
        z = dns_lista_lst(await run_in_threadpool(dns_rodar, s["host"], ps_zonas()))
    except (ValueError, DnsErro) as ex:
        return erro(str(ex), 502)
    return j({"ok": True, "zonas": len(z), "ms": int((time.time() - t0) * 1000)})


async def dns_zonas(req):
    try:
        s = dns_servidor(req.query_params.get("server"))
        z = dns_lista_lst(await run_in_threadpool(uma_vez, "dnsz:" + s["host"].lower(), lambda: dns_rodar(s["host"], ps_zonas())))
    except ValueError as ex:
        return erro(str(ex))
    except DnsErro as ex:
        return erro(str(ex), ex.status)
    z = [x for x in z if not x.get("is_auto") and str(x.get("zone_name", "")).lower() not in DNS_ZONAS_AUTO]
    return j({"ok": True, "server": s["id"], "zonas": z})


DNS_REG_CACHE = {}   # (host, zona) -> (time.time(), registros): zona lida por inteiro há pouco
DNS_REG_CACHE_S = 60


def dns_reg_cache_limpar(host, zona):
    DNS_REG_CACHE.pop((host.lower(), zona.lower()), None)


async def dns_lista(req):
    """Registros da zona. Com limite=N devolve só os N primeiros (a tela abre na hora) enquanto o
    navegador já pede a zona inteira em paralelo. A zona inteira fica guardada 60 s; ↻ (atualizar=1) lê de novo."""
    try:
        s = dns_servidor(req.query_params.get("server"))
        zona = dns_zona(req.query_params.get("zona"))
        try:
            limite = max(0, min(int(req.query_params.get("limite") or 0), 1000))
        except ValueError:
            limite = 0
        chave = (s["host"].lower(), zona.lower())
        c = DNS_REG_CACHE.get(chave)
        if req.query_params.get("atualizar") == "1":
            c = None
        if c and time.time() - c[0] < DNS_REG_CACHE_S:
            return j({"ok": True, "server": s["id"], "zona": zona, "registros": c[1], "completo": True, "cache": True})
        regs = dns_lista_lst(await run_in_threadpool(uma_vez, f"dnsr:{s['host'].lower()}:{zona.lower()}:{limite}", lambda: dns_rodar(s["host"], ps_registros(zona, limite))))
    except ValueError as ex:
        return erro(str(ex))
    except DnsErro as ex:
        return erro(str(ex), ex.status)
    completo = not limite or len(regs) < limite
    if completo:
        DNS_REG_CACHE[chave] = (time.time(), regs)
    return j({"ok": True, "server": s["id"], "zona": zona, "registros": regs, "completo": completo})


def gerar_xlsx_dns(servidor, zona, regs, gerado_em, usuario):
    from openpyxl import Workbook
    from openpyxl.styles import Font, PatternFill
    from openpyxl.utils import get_column_letter
    F, AZUL = "Arial", "1F6FEB"
    wb = Workbook()
    ws = wb.active
    ws.title = "Registros"
    ws["A1"] = f"Zona {zona}"
    ws["A1"].font = Font(name=F, size=14, bold=True, color=AZUL)
    ws["A2"] = f"Servidor {servidor} · {len(regs)} registros · gerado em {gerado_em} por {usuario} (Phantom)"
    ws["A2"].font = Font(name=F, size=9, color="667085")
    cols = [("Nome", 30), ("FQDN", 44), ("Tipo", 9), ("TTL", 11), ("Valor", 52)]
    cab = 4
    for i, (nome, larg) in enumerate(cols, 1):
        c = ws.cell(row=cab, column=i, value=nome)
        c.font = Font(name=F, bold=True, color="FFFFFF", size=10)
        c.fill = PatternFill("solid", fgColor=AZUL)
        ws.column_dimensions[get_column_letter(i)].width = larg
    fonte = Font(name=F, size=10)
    for k, r in enumerate(regs, cab + 1):
        nome = str(r.get("name") or "")
        fqdn = zona if nome in ("@", "") else f"{nome}.{zona}"
        for i, v in enumerate([nome, fqdn, str(r.get("type") or ""), str(r.get("ttl") or ""), str(r.get("value") or "")], 1):
            ws.cell(row=k, column=i, value=v).font = fonte
    ws.freeze_panes = ws.cell(row=cab + 1, column=1)
    ws.auto_filter.ref = f"A{cab}:E{cab + max(1, len(regs))}"
    buf = io.BytesIO()
    wb.save(buf)
    return buf.getvalue()


async def dns_exportar(req):
    """Excel com os registros que a tela já leu (o navegador manda a lista; nada é lido de novo no Windows)."""
    try:
        d = await req.json()
        s = dns_servidor(d.get("server"))
        zona = dns_zona(d.get("zona"))
        regs = d.get("registros")
        if not isinstance(regs, list) or len(regs) > 200000:
            raise ValueError("Lista de registros inválida.")
        regs = [x for x in regs if isinstance(x, dict)]
    except ValueError as ex:
        return erro(str(ex))
    except Exception:
        return erro("Pedido inválido.")
    agora_dt = datetime.now(FUSO)
    dados = await run_in_threadpool(gerar_xlsx_dns, s["nome"], zona, regs, agora_dt.strftime("%d/%m/%Y %H:%M"), req.state.usuario["usuario"])
    nome = f"dns-{re.sub(r'[^A-Za-z0-9._-]', '_', zona)}-{agora_dt.strftime('%Y-%m-%d-%H%M')}.xlsx"
    auditar(req, "dns", "exportou zona DNS (Excel)", zona, {"servidor": s["nome"], "registros": len(regs)})
    return Response(dados, media_type="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet",
                    headers={"Content-Disposition": f'attachment; filename="{nome}"', "Cache-Control": "no-store"})


# ---------- NSLookup: roda o nslookup.exe no próprio servidor DNS (igual abrir o prompt nele) e devolve o texto
def ps_nslookup(nome):
    # nome já validado (só letras, números, ponto, hífen, _ e :); cmd /c junta a saída de erro sem disparar erro no PowerShell
    return ("$o = cmd.exe /c " + dns_q("nslookup " + nome + " 2>&1") + " | Out-String\n"
            "[pscustomobject]@{ saida = $o.TrimEnd() } | ConvertTo-Json -Compress")


async def dns_nslookup(req):
    try:
        d = await req.json()
    except Exception:
        return erro("Pedido inválido.")
    nome = str(d.get("nome") or "").strip()
    if not nome or len(nome) > 253 or not re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_.:-]*", nome):
        return erro("Informe um nome (ex.: app01.acme.com.br) ou um IP.")
    try:
        s = dns_servidor(d.get("server"))
        r = await run_in_threadpool(dns_rodar, s["host"], ps_nslookup(nome))
    except ValueError as ex:
        return erro(str(ex))
    except DnsErro as ex:
        return erro(str(ex), ex.status)
    saida = str((r or {}).get("saida") or "") if isinstance(r, dict) else ""
    return j({"ok": True, "servidor": s["nome"], "host": s["host"], "nome": nome, "saida": saida})


DNS_HIST_BASE = "categoria='dns' AND acao LIKE '% registro DNS'"


def dns_hist_item(r):
    try:
        d = json.loads(r.get("detalhe") or "{}")
    except ValueError:
        d = {}
    return {"id": r.get("id"), "quando": r["quando"], "usuario": r["usuario"], "acao": r["acao"].split(" ")[0], "alvo": r["alvo"],
            "ok": r["resultado"] == "ok", "tipo": d.get("tipo", ""), "zona": d.get("zona", ""), "nome": d.get("nome", ""),
            "servidor": d.get("servidor", ""), "antes": d.get("antes", ""), "depois": d.get("depois", ""), "ticket": d.get("ticket", ""),
            "erro": d.get("erro", "")}


async def dns_historico(req):
    """Sem ?pagina: as 30 últimas (tela de Registros). Com ?pagina: histórico paginado com filtros
    de, ate (AAAA-MM-DD), acao (criou|alterou|removeu|falhou), usuario, zona, tipo (A|CNAME), busca."""
    q = req.query_params
    if "pagina" not in q:
        with closing(conectar()) as c:
            rs = [dict(r) for r in c.execute(f"SELECT * FROM auditoria WHERE {DNS_HIST_BASE} ORDER BY id DESC LIMIT 30")]
        for r in rs:
            try:
                r["detalhe"] = json.loads(r["detalhe"]) if r["detalhe"] else {}
            except Exception:
                r["detalhe"] = {}
        return j({"ok": True, "itens": rs})
    w, a = [DNS_HIST_BASE], []
    if re.fullmatch(r"\d{4}-\d{2}-\d{2}", q.get("de") or ""):
        w.append("quando >= ?"); a.append(q["de"])
    if re.fullmatch(r"\d{4}-\d{2}-\d{2}", q.get("ate") or ""):
        w.append("quando < ?"); a.append((datetime.strptime(q["ate"], "%Y-%m-%d") + timedelta(days=1)).strftime("%Y-%m-%d"))
    ac = q.get("acao") or ""
    if ac == "falhou":
        w.append("resultado <> 'ok'")
    elif ac in ("criou", "alterou", "removeu"):
        w.append("acao = ? AND resultado = 'ok'"); a.append(f"{ac} registro DNS")
    if q.get("usuario"):
        w.append("usuario = ?"); a.append(q["usuario"])
    if q.get("zona"):
        w.append("json_extract(detalhe, '$.zona') = ?"); a.append(q["zona"])
    if q.get("tipo") in ("A", "CNAME"):
        w.append("json_extract(detalhe, '$.tipo') = ?"); a.append(q["tipo"])
    r = _log_pagina(req, "auditoria", w, a, ["alvo", "usuario", "detalhe"])
    r["itens"] = [dns_hist_item(x) for x in r["itens"]]
    with closing(conectar()) as c:
        r["total"] = c.execute(f"SELECT COUNT(*) FROM auditoria WHERE {DNS_HIST_BASE}").fetchone()[0]
        r["usuarios"] = [x[0] for x in c.execute(f"SELECT DISTINCT usuario FROM auditoria WHERE {DNS_HIST_BASE} ORDER BY usuario")]
        r["zonas"] = [x[0] for x in c.execute(f"SELECT DISTINCT json_extract(detalhe, '$.zona') z FROM auditoria WHERE {DNS_HIST_BASE} AND z IS NOT NULL ORDER BY z")]
    return j(r)


async def dns_calendario(req):
    """Alterações por dia de um mês: ?mes=AAAA-MM → {"dias": {"AAAA-MM-DD": {"criou": n, "alterou": n, "removeu": n, "falhou": n}}}"""
    mes = req.query_params.get("mes") or agora_sp().strftime("%Y-%m")
    if not re.fullmatch(r"\d{4}-\d{2}", mes):
        return erro("Mês inválido.")
    dias = {}
    with closing(conectar()) as c:
        for dia, acao, res, n in c.execute(f"SELECT substr(quando,1,10), acao, resultado, COUNT(*) FROM auditoria WHERE {DNS_HIST_BASE} "
                                           "AND substr(quando,1,7) = ? GROUP BY 1, 2, 3", (mes,)):
            k = "falhou" if res != "ok" else acao.split(" ")[0]
            dd = dias.setdefault(dia, {"criou": 0, "alterou": 0, "removeu": 0, "falhou": 0})
            dd[k] = dd.get(k, 0) + n
    return j({"ok": True, "mes": mes, "hoje": agora_sp().strftime("%Y-%m-%d"), "dias": dias})


async def dns_alterar(req):
    """acao: criar | alterar | remover · tipo: A | CNAME. Alterar e remover pedem a senha."""
    if (m := exigir_operador(req)):
        return erro(m, 403)
    d = await corpo(req)
    acao, tipo = d.get("acao"), str(d.get("tipo") or "").upper()
    if acao not in ("criar", "alterar", "remover") or tipo not in ("A", "CNAME"):
        return erro("Operação inválida.")
    ticket = str(d.get("ticket") or "").strip()[:60]
    if not ticket:
        return erro("Preencha o número da mudança / ticket (ex.: CHG0123456).")
    try:
        srv, zona = dns_servidor(d.get("server")), dns_zona(d.get("zona"))
        nome = str(d.get("nome") or "").strip().rstrip(".")
        if nome.lower().endswith("." + zona.lower()):
            nome = nome[: -len(zona) - 1]
        if nome.lower() == zona.lower():
            nome = "@"
        if not DNS_NOME_RE.fullmatch(nome):
            raise ValueError("Nome inválido (use letras, números, hífen; ex.: app01 ou app01.lab).")
        if tipo == "A":
            if acao == "criar":
                ips = list(dict.fromkeys(dns_ip(x) for x in (d.get("ips") or []) if str(x).strip()))
                if not ips:
                    raise ValueError("Informe ao menos um IP.")
                script, antes, depois = ps_criar_a(zona, nome, ips), "", ", ".join(ips)
            else:
                atual = dns_ip(d.get("ip"))
                if acao == "remover":
                    script, antes, depois = ps_remover(zona, nome, "A", atual), atual, ""
                else:
                    novo = dns_ip(d.get("novo"))
                    if novo == atual:
                        raise ValueError("O novo IP é igual ao atual.")
                    script, antes, depois = ps_alterar(zona, nome, "A", atual, novo), atual, novo
        else:
            alvo = str(d.get("alias") or "").strip()
            if not DNS_FQDN_RE.fullmatch(alvo):
                raise ValueError("Destino inválido: use o nome completo (FQDN), ex.: web01.acme.com.br.")
            if acao == "criar":
                if nome == "@":
                    raise ValueError("A raiz da zona (@) não pode ser CNAME.")
                script, antes, depois = ps_criar_cname(zona, nome, alvo), "", alvo
            elif acao == "remover":
                script, antes, depois = ps_remover(zona, nome, "CNAME", alvo), alvo, ""
            else:
                novo = str(d.get("novo") or "").strip()
                if not DNS_FQDN_RE.fullmatch(novo):
                    raise ValueError("Novo destino inválido: use o nome completo (FQDN).")
                if novo.rstrip(".").lower() == alvo.rstrip(".").lower():
                    raise ValueError("O novo destino é igual ao atual.")
                script, antes, depois = ps_alterar(zona, nome, "CNAME", alvo, novo), alvo, novo
    except ValueError as ex:
        return erro(str(ex))
    if acao != "criar":
        if (msg := await checar_senha(req, d.get("senha", ""))):
            return erro(msg, 401)
    fqdn = zona if nome == "@" else f"{nome}.{zona}"
    rot = {"criar": "criou", "alterar": "alterou", "remover": "removeu"}[acao]
    det = {"tipo": tipo, "servidor": srv["nome"], "zona": zona, "nome": nome, "antes": antes, "depois": depois, "ticket": ticket}
    dns_reg_cache_limpar(srv["host"], zona)
    wh = {"Registro": fqdn, "Tipo": tipo, "Servidor": srv["nome"], "Zona": zona, "Antes": antes, "Depois": depois, "Ticket": ticket,
          "Usuário": req.state.usuario["usuario"]}
    try:
        await run_in_threadpool(dns_rodar, srv["host"], script)
    except DnsErro as ex:
        webhook_enfileirar("dns", f"DNS: falha ao {acao} registro", f"{req.state.usuario['usuario']} tentou {acao} o registro {fqdn} ({tipo}).", "erro",
                           {**wh, "Erro": str(ex)[:300]})
        auditar(req, "dns", f"{rot} registro DNS", fqdn, {**det, "erro": str(ex)}, resultado="falhou")
        return erro(str(ex), 409 if "ja " in str(ex).lower() or "já " in str(ex).lower() else ex.status)
    dns_reg_cache_limpar(srv["host"], zona)
    webhook_enfileirar("dns", f"DNS: registro {'criado' if acao == 'criar' else 'alterado' if acao == 'alterar' else 'removido'}",
                       f"{req.state.usuario['usuario']} {rot} o registro {fqdn} ({tipo}).", "info", wh)
    auditar(req, "dns", f"{rot} registro DNS", fqdn, det)
    return j({"ok": True, "fqdn": fqdn})


# ---------------------------------------------------------------- Syslog: coletor em processo separado + telas
SYSLOG_DIR = DATA / "syslog"
SYSLOG_DB = SYSLOG_DIR / "syslog.db"
SYSLOG_PORTA = int(os.environ.get("PHANTOM_SYSLOG_PORTA") or 514)
SYSLOG_SEVS = ("critico", "alto", "medio", "info")
SYSLOG_FABRICA = [  # (nome, fabricante, severidade, alerta, modo, condições, extrair)
    ("BGP Neighbor Down", "Cisco", "critico", 1, "todas", [("codigo", "igual", "%BGP-5-ADJCHANGE"), ("mensagem", "regex", r"\bDown\b")], r"neighbor (?<vizinho>\S+)"),
    ("BGP Neighbor Up", "Cisco", "info", 0, "todas", [("codigo", "igual", "%BGP-5-ADJCHANGE"), ("mensagem", "regex", r"\bUp\b")], r"neighbor (?<vizinho>\S+)"),
    ("Interface Down", "Cisco", "alto", 1, "todas", [("codigo", "igual", "%LINK-3-UPDOWN"), ("mensagem", "contem", "changed state to down")], r"Interface (?<interface>[^,]+), changed"),
    ("Interface Up", "Cisco", "info", 0, "todas", [("codigo", "igual", "%LINK-3-UPDOWN"), ("mensagem", "contem", "changed state to up")], r"Interface (?<interface>[^,]+), changed"),
    ("Line Protocol Down", "Cisco", "medio", 0, "todas", [("codigo", "igual", "%LINEPROTO-5-UPDOWN"), ("mensagem", "contem", "changed state to down")], r"Interface (?<interface>[^,]+), changed"),
    ("Config Change", "Cisco", "info", 0, "todas", [("codigo", "igual", "%SYS-5-CONFIG_I")], r"Configured from (?<origem>.+?) by (?<usuario>\S+)"),
    ("Authentication Failure", "Cisco", "alto", 0, "todas", [("codigo", "igual", "%SEC_LOGIN-4-LOGIN_FAILED")], r"\[user: (?<usuario>[^\]]*)\].*\[Source: (?<ip>[^\]]+)\]"),
    ("Power Supply Failure", "Cisco", "critico", 1, "todas", [("codigo", "comeca", "%PLATFORM_ENV-1-PWR")], r"(?<fonte>Power Supply \d+)"),
    ("Interface Down", "Juniper", "alto", 1, "todas", [("codigo", "igual", "SNMP_TRAP_LINK_DOWN")], r"ifName (?<interface>\S+)"),
    ("Interface Up", "Juniper", "info", 0, "todas", [("codigo", "igual", "SNMP_TRAP_LINK_UP")], r"ifName (?<interface>\S+)"),
    ("BGP Neighbor Down", "Juniper", "critico", 1, "todas", [("codigo", "contem", "BGP_NEIGHBOR_STATE_CHANGED"), ("mensagem", "regex", r"Established.*(Idle|Active|Connect)")], r"peer (?<vizinho>[0-9a-fA-F.:]+)"),
    ("BGP Neighbor Up", "Juniper", "info", 0, "todas", [("codigo", "contem", "BGP_NEIGHBOR_STATE_CHANGED"), ("mensagem", "regex", r"changed state from \S+ to Established")], r"peer (?<vizinho>[0-9a-fA-F.:]+)"),
    ("Config Commit", "Juniper", "info", 0, "todas", [("codigo", "igual", "UI_COMMIT")], r"User '(?<usuario>[^']+)'"),
    ("Authentication Failure", "Juniper", "alto", 0, "todas", [("codigo", "igual", "SSHD_LOGIN_FAILED")], r"for user '(?<usuario>[^']+)' from host '(?<ip>[^']+)'"),
]


SYSLOG_FABRICA_NOVAS = {("BGP Neighbor Up", "Juniper")}  # regras de fábrica criadas depois da primeira versão
SYSLOG_FABRICA_TROCAS = {  # condições antigas de regras de fábrica -> trocadas pelas atuais (só se o usuário não editou)
    # Junos novo manda RPD_BGP_NEIGHBOR_STATE_CHANGED (antes BGP_NEIGHBOR_STATE_CHANGED): "começa com BGP_" não pegava
    ("BGP Neighbor Down", "Juniper"): [("codigo", "comeca", "BGP_"), ("mensagem", "regex", r"Established.*(Idle|Active|Connect)")],
    ("BGP Neighbor Up", "Juniper"): [("codigo", "comeca", "BGP_"), ("mensagem", "regex", r"changed state from \S+ to Established")],
}


def _sx_conds_json(conds):
    return json.dumps([{"campo": c, "op": o, "valor": v} for c, o, v in conds], ensure_ascii=False)


SYSLOG_NOMES_ANTIGOS = {  # nome antigo das regras de fábrica -> nome técnico atual
    ("BGP vizinho caiu", "Cisco"): "BGP Neighbor Down",
    ("BGP vizinho voltou", "Cisco"): "BGP Neighbor Up",
    ("Interface caiu", "Cisco"): "Interface Down",
    ("Interface voltou", "Cisco"): "Interface Up",
    ("Interface UP", "Cisco"): "Interface Up",
    ("Protocolo de linha caiu", "Cisco"): "Line Protocol Down",
    ("Configuração alterada", "Cisco"): "Config Change",
    ("Login falhou", "Cisco"): "Authentication Failure",
    ("Fonte de energia com falha", "Cisco"): "Power Supply Failure",
    ("Interface caiu", "Juniper"): "Interface Down",
    ("Interface voltou", "Juniper"): "Interface Up",
    ("BGP vizinho caiu", "Juniper"): "BGP Neighbor Down",
    ("Commit de configuração", "Juniper"): "Config Commit",
    ("Login falhou", "Juniper"): "Authentication Failure",
}


def _syslog_renomear_fabrica(c):
    """Troca o nome das regras de fábrica que ainda estão com o nome antigo (não mexe no que o usuário já renomeou)."""
    trocadas = []
    for (antigo, fab), novo in SYSLOG_NOMES_ANTIGOS.items():
        for r in c.execute("SELECT id FROM syslog_regras WHERE fabrica=1 AND nome=? AND fabricante=?", (antigo, fab)).fetchall():
            c.execute("UPDATE syslog_regras SET nome=? WHERE id=?", (novo, r["id"]))
            trocadas.append((novo, r["id"]))
    if trocadas and SYSLOG_DB.exists():  # eventos já gravados passam a mostrar o nome novo
        try:
            with closing(sqlite3.connect(SYSLOG_DB, timeout=10)) as s, s:
                s.executemany("UPDATE eventos SET regra=? WHERE regra_id=?", trocadas)
        except sqlite3.Error:
            pass


SYSLOG_CATS_PADRAO = [  # (nome do quadro, cor, nomes das regras padrão que entram nele)
    ("Interface Down", "#f47067", ["Interface Down"]), ("Interface Up", "#3fb984", ["Interface Up"]),
    ("BGP Down", "#f47067", ["BGP Neighbor Down"]), ("BGP Up", "#3fb984", ["BGP Neighbor Up"]),
    ("Power Supply", "#f0883e", ["Power Supply Failure"]), ("Authentication Failure", "#f0c674", ["Authentication Failure"]),
    ("Config Change", "#7cb7ff", ["Config Change", "Config Commit"]),
]
SYSLOG_CORES = ("#f47067", "#3fb984", "#f0883e", "#f0c674", "#7cb7ff", "#b392f0", "#39c5cf", "#9aa7b4")


def syslog_semear_categorias():
    """Quadros do dashboard (categorias): tabela, coluna na regra e os 7 padrão, uma vez só."""
    with _db_lock, closing(conectar()) as c, c:
        c.execute("CREATE TABLE IF NOT EXISTS syslog_categorias(id INTEGER PRIMARY KEY, nome TEXT NOT NULL, cor TEXT NOT NULL DEFAULT '#7cb7ff', "
                  "ordem INTEGER NOT NULL DEFAULT 0, criado TEXT)")
        if "categoria_id" not in [r[1] for r in c.execute("PRAGMA table_info(syslog_regras)")]:
            c.execute("ALTER TABLE syslog_regras ADD COLUMN categoria_id INTEGER")
        if c.execute("SELECT 1 FROM config WHERE chave='syslog_categorias_semeadas'").fetchone():
            return
        c.execute("INSERT INTO config(chave, valor) VALUES('syslog_categorias_semeadas','1') ON CONFLICT(chave) DO NOTHING")
        if c.execute("SELECT COUNT(*) FROM syslog_categorias").fetchone()[0]:
            return
        for i, (nome, cor, regras) in enumerate(SYSLOG_CATS_PADRAO):
            cid = c.execute("INSERT INTO syslog_categorias(nome, cor, ordem, criado) VALUES(?,?,?,?)", (nome, cor, i, agora())).lastrowid
            c.executemany("UPDATE syslog_regras SET categoria_id=? WHERE nome=? AND categoria_id IS NULL", [(cid, r) for r in regras])


def syslog_categorias_lista():
    with closing(conectar()) as c:
        cats = [dict(r) for r in c.execute("SELECT id, nome, cor, ordem FROM syslog_categorias ORDER BY ordem, id")]
        n = {r["categoria_id"]: r["n"] for r in c.execute("SELECT categoria_id, COUNT(*) AS n FROM syslog_regras WHERE categoria_id IS NOT NULL GROUP BY categoria_id")}
    for x in cats:
        x["regras"] = n.get(x["id"], 0)
    return cats


async def syslog_categorias(req):
    if req.method == "GET":
        return j({"ok": True, "categorias": syslog_categorias_lista(), "cores": SYSLOG_CORES})
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    lst = d.get("categorias")
    if not isinstance(lst, list) or len(lst) > 30:
        return erro("Lista de quadros inválida (até 30).")
    limpas = []
    for i, x in enumerate(lst, 1):
        nome = str((x or {}).get("nome") or "").strip()[:40]
        cor = str((x or {}).get("cor") or "").strip().lower()
        if not nome:
            return erro(f"Quadro {i}: dê um nome.")
        if not re.fullmatch(r"#[0-9a-f]{6}", cor):
            return erro(f"Quadro {i}: cor inválida.")
        try:
            cid = int(x.get("id") or 0) or None
        except (TypeError, ValueError):
            cid = None
        limpas.append((cid, nome, cor))
    if len({n.lower() for _, n, _ in limpas}) != len(limpas):
        return erro("Há dois quadros com o mesmo nome.")
    with _db_lock, closing(conectar()) as c, c:
        existentes = {r["id"] for r in c.execute("SELECT id FROM syslog_categorias")}
        manter = set()
        for i, (cid, nome, cor) in enumerate(limpas):
            if cid in existentes:
                c.execute("UPDATE syslog_categorias SET nome=?, cor=?, ordem=? WHERE id=?", (nome, cor, i, cid))
                manter.add(cid)
            else:
                manter.add(c.execute("INSERT INTO syslog_categorias(nome, cor, ordem, criado) VALUES(?,?,?,?)", (nome, cor, i, agora())).lastrowid)
        fora = existentes - manter
        for cid in fora:  # quadro removido: as regras continuam, só saem do quadro
            c.execute("UPDATE syslog_regras SET categoria_id=NULL WHERE categoria_id=?", (cid,))
            c.execute("DELETE FROM syslog_categorias WHERE id=?", (cid,))
    auditar(req, "syslog", "alterou os quadros do dashboard de syslog", ", ".join(n for _, n, _ in limpas))
    return j({"ok": True, "categorias": syslog_categorias_lista()})


def syslog_semear():
    with _db_lock, closing(conectar()) as c, c:
        cols = [r[1] for r in c.execute("PRAGMA table_info(syslog_regras)")]
        if "modo" not in cols:  # regras por condições (E/OU) + extração opcional
            c.execute("ALTER TABLE syslog_regras ADD COLUMN modo TEXT NOT NULL DEFAULT 'todas'")
            c.execute("ALTER TABLE syslog_regras ADD COLUMN condicoes TEXT NOT NULL DEFAULT ''")
            c.execute("ALTER TABLE syslog_regras ADD COLUMN extrair TEXT NOT NULL DEFAULT ''")
        if "horario" not in [r[1] for r in c.execute("PRAGMA table_info(syslog_regras)")]:  # janela de horário da regra
            c.execute("ALTER TABLE syslog_regras ADD COLUMN horario TEXT NOT NULL DEFAULT ''")
        semeadas = c.execute("SELECT valor FROM config WHERE chave='syslog_regras_semeadas'").fetchone()
        tem = c.execute("SELECT COUNT(*) FROM syslog_regras").fetchone()[0]
        if tem or semeadas:  # regras padrão entram uma vez só: se o usuário apagar, não voltam sozinhas
            c.execute("INSERT INTO config(chave, valor) VALUES('syslog_regras_semeadas','1') ON CONFLICT(chave) DO NOTHING")
        if not tem and not semeadas:
            c.execute("INSERT INTO config(chave, valor) VALUES('syslog_regras_semeadas','1') ON CONFLICT(chave) DO NOTHING")
            c.executemany("INSERT INTO syslog_regras(nome, fabricante, padrao, sev, alerta, ativo, fabrica, criado, modo, condicoes, extrair) "
                          "VALUES(?,?,?,?,?,1,1,?,?,?,?)",
                          [(n, f, ex, sv, a, agora(), mo, _sx_conds_json(co), ex) for n, f, sv, a, mo, co, ex in SYSLOG_FABRICA])
            return
        _syslog_renomear_fabrica(c)
        for n, f, sv, a, mo, co, ex in SYSLOG_FABRICA:  # regra de fábrica nova em instalação existente: entra uma vez (se o usuário apagar, não volta)
            if (n, f) not in SYSLOG_FABRICA_NOVAS:
                continue
            chave = f"syslog_fabrica_nova:{n}|{f}"
            if c.execute("SELECT 1 FROM config WHERE chave=?", (chave,)).fetchone():
                continue
            if not c.execute("SELECT 1 FROM syslog_regras WHERE nome=? AND fabricante=?", (n, f)).fetchone():
                c.execute("INSERT INTO syslog_regras(nome, fabricante, padrao, sev, alerta, ativo, fabrica, criado, modo, condicoes, extrair) VALUES(?,?,?,?,?,1,1,?,?,?,?)",
                          (n, f, ex, sv, a, agora(), mo, _sx_conds_json(co), ex))
            c.execute("INSERT INTO config(chave, valor) VALUES(?, '1') ON CONFLICT(chave) DO NOTHING", (chave,))
        fab = {(n, f): (mo, co, ex) for n, f, sv, a, mo, co, ex in SYSLOG_FABRICA}
        for (n, f), antigas in SYSLOG_FABRICA_TROCAS.items():
            c.execute("UPDATE syslog_regras SET condicoes=? WHERE fabrica=1 AND nome=? AND fabricante=? AND condicoes=?",
                      (_sx_conds_json(fab[(n, f)][1]), n, f, _sx_conds_json(antigas)))
        for r in c.execute("SELECT id, nome, fabricante, padrao, fabrica FROM syslog_regras WHERE condicoes=''").fetchall():
            if r["fabrica"] and (r["nome"], r["fabricante"]) in fab:  # de fábrica: troca pelo formato novo
                mo, co, ex = fab[(r["nome"], r["fabricante"])]
                c.execute("UPDATE syslog_regras SET modo=?, condicoes=?, extrair=?, padrao=? WHERE id=?", (mo, _sx_conds_json(co), ex, ex, r["id"]))
            else:  # do time: o regex antigo vira uma condição "mensagem regex" e continua extraindo os mesmos campos
                p = r["padrao"] or ""
                c.execute("UPDATE syslog_regras SET modo='todas', condicoes=?, extrair=? WHERE id=?",
                          (_sx_conds_json([("mensagem", "regex", p)]), p if "(?<" in p else "", r["id"]))


def _sx_motor():
    """Motor de regras do coletor (mesma avaliação na tela de teste e no coletor)."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("syslog_coletor", BASE / "syslog_coletor.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


SX_MOTOR = _sx_motor()


def syslog_compilar(padrao):
    return re.compile(re.sub(r"\(\?<([A-Za-z_][A-Za-z0-9_]*)>", r"(?P<\1>", padrao))


_syslog_proc = {"p": None, "inicio": 0.0, "quedas": 0, "erro": ""}


def syslog_supervisor():
    """Sobe o coletor (processo separado) quando o syslog está ligado, reinicia se cair e para quando desligam."""
    import subprocess
    log_arq = SYSLOG_DIR / "coletor.log"
    while True:
        batida("syslog-supervisor")
        try:
            ligado = cfg().get("syslog_rx_ativo") == "1"
            p = _syslog_proc["p"]
            vivo = p is not None and p.poll() is None
            if ligado and not vivo:
                if p is not None:  # caiu
                    _syslog_proc["quedas"] += 1
                    _syslog_proc["erro"] = f"o coletor parou (código {p.returncode}); veja syslog/coletor.log"
                    if time.time() - _syslog_proc["inicio"] < 30:
                        time.sleep(30)  # caindo logo ao subir: espera antes de tentar de novo
                SYSLOG_DIR.mkdir(parents=True, exist_ok=True)
                if log_arq.exists() and log_arq.stat().st_size > 5 * 1024 * 1024:
                    log_arq.replace(SYSLOG_DIR / "coletor.log.1")
                f = open(log_arq, "a", encoding="utf-8")
                _syslog_proc["p"] = subprocess.Popen([sys.executable, str(BASE / "syslog_coletor.py")], stdout=f, stderr=subprocess.STDOUT,
                                                     env={**os.environ, "DATA_DIR": str(DATA), "PHANTOM_SYSLOG_PORTA": str(SYSLOG_PORTA), "PHANTOM_PAI_PID": str(os.getpid())})
                _syslog_proc["inicio"] = time.time()
            elif not ligado and vivo:
                p.terminate()
                try:
                    p.wait(10)
                except Exception:
                    p.kill()
                _syslog_proc.update(p=None, erro="")
        except Exception as ex:
            _syslog_proc["erro"] = str(ex)
        time.sleep(5)


def _syslog_parar_ao_sair():
    p = _syslog_proc["p"]
    if p is not None and p.poll() is None:
        p.terminate()


atexit.register(_syslog_parar_ao_sair)


def syslog_db():
    if not SYSLOG_DB.exists():
        return None
    c = sqlite3.connect(f"file:{SYSLOG_DB}?mode=ro", uri=True, timeout=5)
    c.row_factory = sqlite3.Row
    return c


def syslog_estado():
    e = {"ligado": cfg().get("syslog_rx_ativo") == "1", "porta": SYSLOG_PORTA, "rodando": False, "erro": _syslog_proc["erro"], "quedas": _syslog_proc["quedas"]}
    c = syslog_db()
    if c:
        with closing(c):
            try:
                d = {r["chave"]: r["valor"] for r in c.execute("SELECT * FROM estado")}
            except sqlite3.Error:
                d = {}
        bat = float(d.get("batimento") or 0)
        e.update(rodando=e["ligado"] and time.time() - bat < 15, batimento=bat, recebidas_processo=int(d.get("recebidas") or 0),
                 regras=int(d.get("regras") or 0), aviso_disco=d.get("aviso_disco", ""))
    try:
        e["disco_bruto"] = sum(f.stat().st_size for f in (SYSLOG_DIR / "bruto").glob("syslog-*")) if (SYSLOG_DIR / "bruto").exists() else 0
        e["disco_eventos"] = SYSLOG_DB.stat().st_size if SYSLOG_DB.exists() else 0
        e["disco_livre"] = shutil.disk_usage(DATA).free
    except OSError:
        pass
    return e


def _syslog_circuitos():
    with closing(conectar()) as c:
        cs = [dict(r) for r in c.execute("SELECT c.id, c.nome, c.host, c.interface, c.vizinho, c.papel, c.equipamento, g.nome AS grupo "
                                          "FROM circuitos c JOIN grupos g ON g.id = c.grupo_id")]
    for x in cs:
        x["ip"] = (x["host"] or "").split(":")[0].strip()
    return cs


def _if_norm(n):
    """GigabitEthernet0/2 e Gi0/2 viram a mesma coisa para comparar."""
    n = (n or "").strip().lower().replace(" ", "")
    m = re.match(r"([a-z\-]+)([0-9/.:]+)$", n)
    return (m.group(1)[:2] + m.group(2)) if m else n


def syslog_impacto(ev, circuitos):
    campos = ev.get("campos") or {}
    for c in circuitos:
        if c["ip"] != ev["ip"]:
            continue
        if campos.get("interface") and c["interface"] and _if_norm(campos["interface"]) == _if_norm(c["interface"]):
            return c
        if campos.get("vizinho") and c.get("vizinho") and campos["vizinho"].strip() == c["vizinho"].strip():
            return c
    return None


def _syslog_dashboard(horas, de=None, ate=None):
    agora_dt = agora_sp()
    if de and ate:  # janela escolhida no zoom do gráfico
        desde, fim = de, min(ate, agora_dt + timedelta(minutes=1))
    else:
        desde, fim = agora_dt - timedelta(hours=horas), agora_dt + timedelta(minutes=1)
    span_h = (fim - desde).total_seconds() / 3600 if de else horas
    passo = 1 if span_h <= 6 else 5 if span_h <= 24 else 60  # minutos por barra
    d = {"ok": True, "horas": horas, "estado": syslog_estado(), "serie": [], "passo": passo, "kpi": {}, "top_regras": [], "top_ips": [],
         "eventos": [], "impacto": [], "de": desde.strftime("%Y-%m-%d %H:%M") if de else "", "ate": fim.strftime("%Y-%m-%d %H:%M") if de else ""}
    c = syslog_db()
    if not c:
        return d
    circuitos = _syslog_circuitos()
    nomes = {x["ip"]: x["equipamento"] for x in circuitos if x["equipamento"]}
    with closing(c):
        ini, fim_m = desde.strftime("%Y-%m-%d %H:%M"), fim.strftime("%Y-%m-%d %H:%M")
        por_min = {r["minuto"]: r["n"] for r in c.execute("SELECT minuto, SUM(n) AS n FROM minutos WHERE minuto >= ? AND minuto < ? GROUP BY minuto", (ini, fim_m))}
        total = sum(por_min.values())
        pico_min, pico_n = max(por_min.items(), key=lambda x: x[1]) if por_min else ("", 0)
        baldes = {}
        for mi, n in por_min.items():
            t = datetime.strptime(mi, "%Y-%m-%d %H:%M")
            b = t - timedelta(minutes=(t.hour * 60 + t.minute) % passo)
            baldes[b] = baldes.get(b, 0) + n
        t = desde.replace(second=0, microsecond=0)
        t -= timedelta(minutes=(t.hour * 60 + t.minute) % passo)
        while t < fim:
            d["serie"].append([t.strftime("%Y-%m-%d %H:%M"), baldes.get(t, 0)])
            t += timedelta(minutes=passo)
        ini_s, fim_s = desde.strftime("%Y-%m-%d %H:%M:%S"), fim.strftime("%Y-%m-%d %H:%M:00")
        ev_n = {r["sev"]: r["n"] for r in c.execute("SELECT sev, COUNT(*) AS n FROM eventos WHERE quando >= ? AND quando < ? GROUP BY sev", (ini_s, fim_s))}
        d["top_regras"] = [{"nome": f"{r['regra']} · {r['fabricante']}", "n": r["n"]} for r in c.execute(
            "SELECT regra, fabricante, COUNT(*) AS n FROM eventos WHERE quando >= ? AND quando < ? GROUP BY regra_id ORDER BY n DESC LIMIT 12", (ini_s, fim_s))]
        d["por_regra"] = {r["regra"]: r["n"] for r in c.execute(  # contagem por nome de regra na janela (quadros de categoria)
            "SELECT regra, COUNT(*) AS n FROM eventos WHERE quando >= ? AND quando < ? GROUP BY regra", (ini_s, fim_s))}
        d["janela"] = {"de": desde.strftime("%Y-%m-%d %H:%M"), "ate": fim.strftime("%Y-%m-%d %H:%M")}
        por_id = {r["regra_id"]: r["n"] for r in c.execute(
            "SELECT regra_id, COUNT(*) AS n FROM eventos WHERE quando >= ? AND quando < ? GROUP BY regra_id", (ini_s, fim_s))}
        d["top_ips"] = [{"nome": f"{nomes.get(r['ip']) + ' · ' if nomes.get(r['ip']) else ''}{r['ip']}", "n": r["n"]} for r in c.execute(
            "SELECT ip, SUM(n) AS n FROM minutos WHERE minuto >= ? AND minuto < ? GROUP BY ip ORDER BY n DESC LIMIT 12", (ini, fim_m))]
        evs = []
        for r in c.execute("SELECT * FROM eventos WHERE quando >= ? AND quando < ? ORDER BY id DESC LIMIT 300", (ini_s, fim_s)):
            e = dict(r)
            try:
                e["campos"] = json.loads(e["campos"] or "{}")
            except ValueError:
                e["campos"] = {}
            evs.append(e)
    for e in evs:
        e["equipamento"] = e["equipamento"] or nomes.get(e["ip"], "")
        if e["sev"] in ("critico", "alto") or e["alerta"]:
            ci = syslog_impacto(e, circuitos)
            if ci:
                d["impacto"].append({**e, "circuito": f"{ci['grupo']} · {ci['nome']} ({ci['papel']})", "circuito_id": ci["id"]})
    d["impacto"] = d["impacto"][:30]
    if "janela" in d:  # quadros do dashboard: soma dos eventos das regras de cada categoria
        with closing(conectar()) as cm:
            reg_cat = {r["id"]: r["categoria_id"] for r in cm.execute("SELECT id, categoria_id FROM syslog_regras WHERE categoria_id IS NOT NULL")}
        soma = {}
        for rid, n in por_id.items():
            if reg_cat.get(rid):
                soma[reg_cat[rid]] = soma.get(reg_cat[rid], 0) + n
        d["categorias"] = [{"id": x["id"], "nome": x["nome"], "cor": x["cor"], "n": soma.get(x["id"], 0)} for x in syslog_categorias_lista()]
    d["eventos"] = evs
    d["kpi"] = {"total": total, "media_s": round(total / max(1, (min(fim, agora_dt) - desde).total_seconds()), 1),
                "pico_min": pico_n, "pico_quando": pico_min, "eventos": sum(ev_n.values()), "criticos": ev_n.get("critico", 0),
                "alertas": sum(1 for e in evs if e["alerta"])}
    c2 = syslog_db()
    if c2:
        with closing(c2):
            _sys_extras(c2, d, desde, fim, circuitos, nomes, total, ev_n)
    return d



# ---------------------------------------------------------------- dashboard de syslog: análises extras (flapping, config, silenciosos...)
SYS_FLAP_JANELA_MIN = 60   # janela deslizante para contar quedas
SYS_FLAP_MIN_QUEDAS = 3    # a partir de quantas quedas na janela vira flapping
SYS_SILENCIO_MIN = 60      # equipamento sem mandar nada há mais que isso = silencioso
_RX_DOWN, _RX_UP = re.compile(r"\bdown\b", re.I), re.compile(r"\bup\b", re.I)


def _sys_sev_grupo(sev_num):
    return 0 if sev_num <= 2 else 1 if sev_num == 3 else 2 if sev_num == 4 else 3  # crítico, alto, médio, informativo


def _sys_objeto(campos):
    if campos.get("interface"):
        return "Interface", str(campos["interface"])
    if campos.get("vizinho"):
        return "BGP", str(campos["vizinho"])
    return None, None


def _sys_ev_dict(r):
    e = dict(r)
    try:
        e["campos"] = json.loads(e["campos"] or "{}")
    except ValueError:
        e["campos"] = {}
    return e


def _sys_trend(pts, desde, fim, n=12):
    """Lista de horários -> n baldes (mini tendência)."""
    span = max(1.0, (fim - desde).total_seconds())
    b = [0] * n
    for t in pts:
        try:
            i = int((datetime.fromisoformat(t[:19]) - desde).total_seconds() / span * n)
        except ValueError:
            continue
        if 0 <= i < n:
            b[i] += 1
    return b


def sys_flapping(c, desde, fim, circuitos, nomes, limite=200, com_eventos=False):
    """Interfaces e vizinhos BGP com Down/Up repetido: conta quedas e o máximo de quedas numa janela deslizante."""
    ini_s, fim_s = desde.strftime("%Y-%m-%d %H:%M:%S"), fim.strftime("%Y-%m-%d %H:%M:00")
    grupos = {}
    sql = ("SELECT id, quando, ip, equipamento, regra, fabricante, json_extract(campos, '$.interface') AS itf, json_extract(campos, '$.vizinho') AS viz"
           + (", linha" if com_eventos else "") + " FROM eventos WHERE quando >= ? AND quando < ? AND (regra LIKE '%down%' OR regra LIKE '%up%') "
           "AND (campos LIKE '%\"interface\"%' OR campos LIKE '%\"vizinho\"%') ORDER BY quando DESC, id DESC LIMIT 300000")
    cache_if = {}
    for r in reversed(c.execute(sql, (ini_s, fim_s)).fetchall()):  # as mais recentes, em ordem cronológica
        nome = r["regra"] or ""
        est = "down" if _RX_DOWN.search(nome) else "up" if _RX_UP.search(nome) else None
        if not est:
            continue
        if r["itf"]:
            tipo, obj = "Interface", str(r["itf"])
            chave = cache_if.get(obj) or cache_if.setdefault(obj, _if_norm(obj))
        elif r["viz"]:
            tipo, obj = "BGP", str(r["viz"])
            chave = obj
        else:
            continue
        k = (r["ip"], tipo, chave)
        g = grupos.get(k)
        if not g:
            g = grupos[k] = {"ip": r["ip"], "equipamento": r["equipamento"] or nomes.get(r["ip"], ""), "tipo": tipo, "objeto": obj,
                             "fabricante": r["fabricante"], "ev": []}
        g["ev"].append((r["quando"], est, r["id"], r["linha"] if com_eventos else ""))
    out = []
    jan = timedelta(minutes=SYS_FLAP_JANELA_MIN)
    for g in grupos.values():
        downs = [datetime.fromisoformat(q[:19]) for q, est, *_ in g["ev"] if est == "down"]
        if not downs:
            continue
        mx, j0 = 0, 0
        for j1 in range(len(downs)):
            while downs[j1] - downs[j0] > jan:
                j0 += 1
            mx = max(mx, j1 - j0 + 1)
        if mx < SYS_FLAP_MIN_QUEDAS:
            continue
        trocas = sum(1 for a, b in zip(g["ev"], g["ev"][1:]) if a[1] != b[1])
        ult = g["ev"][-1]
        ci = syslog_impacto({"ip": g["ip"], "campos": {("interface" if g["tipo"] == "Interface" else "vizinho"): g["objeto"]}}, circuitos)
        recente = datetime.fromisoformat(ult[0][:19]) >= min(fim, agora_sp()) - jan
        x = {"ip": g["ip"], "equipamento": g["equipamento"], "tipo": g["tipo"], "objeto": g["objeto"], "fabricante": g["fabricante"],
             "quedas": len(downs), "subidas": sum(1 for _q, est, *_ in g["ev"] if est == "up"), "trocas": trocas, "max_janela": mx,
             "primeiro": g["ev"][0][0], "ultimo": ult[0], "estado": ult[1], "ativo": recente,
             "circuito": f"{ci['grupo']} · {ci['nome']}" if ci else "", "circuito_id": ci["id"] if ci else None,
             "trend": _sys_trend([q for q, est, *_ in g["ev"] if est == "down"], desde, fim, 24)}
        if com_eventos:
            x["eventos"] = [{"quando": q, "estado": est, "id": i, "linha": ln} for q, est, i, ln in g["ev"][-2000:]]
        out.append(x)
    out.sort(key=lambda x: (not x["ativo"], -x["max_janela"], -x["quedas"], x["ultimo"]), reverse=False)
    return out[:limite]


SYS_BGP_ESTAVEL_MIN = 15   # up há mais de 15 min = Normalizado
SYS_BGP_JUNTO_SEG = 120    # quedas a até 2 min uma da outra = quedas simultâneas
SYS_BGP_HIST_DIAS = 7      # quanto voltar para saber o estado atual de cada sessão
SYS_BGP_BALDES = 30        # pedaços da barra de histórico (estilo página de status)


def _bgp_par(a, b):
    """As duas sessões são as pontas da mesma ligação? Devolve o motivo ou ''."""
    import ipaddress
    if a["ip"] == b["ip"] and (a["equipamento"] or "").lower() == (b["equipamento"] or "").lower():
        return ""
    if a["viz"] == b["ip"] and b["viz"] == a["ip"]:
        return "vizinhos apontam um para o outro"
    try:
        x, y = ipaddress.ip_address(a["viz"]), ipaddress.ip_address(b["viz"])
    except ValueError:
        x = y = None
    if x is not None and x != y and x.version == y.version:
        pfx = 30 if x.version == 4 else 126
        if ipaddress.ip_network(f"{x}/{pfx}", strict=False) == ipaddress.ip_network(f"{y}/{pfx}", strict=False):
            return f"mesma sub-rede /{31 if ipaddress.ip_network(f'{x}/31', strict=False) == ipaddress.ip_network(f'{y}/31', strict=False) and x.version == 4 else pfx}"
    if a["viz"] == b["ip"] or b["viz"] == a["ip"]:
        return "vizinho é o IP do outro equipamento"
    return ""


def bgp_ack_tabela():
    with _db_lock, closing(conectar()) as c, c:
        c.execute("CREATE TABLE IF NOT EXISTS bgp_ack(ip TEXT NOT NULL, vizinho TEXT NOT NULL, quando TEXT NOT NULL, usuario TEXT, PRIMARY KEY(ip, vizinho))")
        c.execute("CREATE TABLE IF NOT EXISTS silencio_ack(ip TEXT PRIMARY KEY, quando TEXT NOT NULL, usuario TEXT)")


def silencio_acks():
    try:
        with closing(conectar()) as c:
            return {r["ip"]: {"quando": r["quando"], "usuario": r["usuario"] or ""} for r in c.execute("SELECT * FROM silencio_ack")}
    except sqlite3.Error:
        return {}


async def syslog_silencio_ack(req):
    """ACK de equipamento silencioso: sai do card até voltar a mandar syslog (se parar de novo, volta). {"ip", "remover"}"""
    if (m := exigir_operador(req)):
        return erro(m, 403)
    d = await corpo(req)
    ip = str(d.get("ip") or "").strip()
    if not ip or len(ip) > 100:
        return erro("Equipamento inválido.")
    quando, usuario = agora_sp().strftime("%Y-%m-%d %H:%M:%S"), (req.state.usuario or {}).get("usuario", "")
    with _db_lock, closing(conectar()) as c, c:
        if d.get("remover"):
            c.execute("DELETE FROM silencio_ack WHERE ip=?", (ip,))
        else:
            c.execute("INSERT OR REPLACE INTO silencio_ack(ip, quando, usuario) VALUES(?,?,?)", (ip, quando, usuario))
    _cache_limpar(("sysdash",))
    nome = str(d.get("equipamento") or "")[:100]
    auditar(req, "syslog", "removeu o ACK de um equipamento silencioso" if d.get("remover") else "deu ACK em um equipamento silencioso",
            f"{nome} ({ip})" if nome else ip, {})
    return j({"ok": True})


def bgp_acks():
    try:
        with closing(conectar()) as c:
            return {(r["ip"], r["vizinho"]): {"quando": r["quando"], "usuario": r["usuario"] or ""} for r in c.execute("SELECT * FROM bgp_ack")}
    except sqlite3.Error:
        return {}


def _cache_limpar(prefixos):
    with _cache_dash_lk_g:
        for k in [k for k in _cache_dash if isinstance(k, tuple) and k and k[0] in prefixos]:
            _cache_dash.pop(k, None)


async def syslog_bgp_ack(req):
    """ACK de uma sessão BGP: some do card e da lista até a próxima queda. {"pontas": [[ip, vizinho], ...], "remover": bool}"""
    if (m := exigir_operador(req)):
        return erro(m, 403)
    d = await corpo(req)
    pontas = [(str(p[0]), str(p[1])) for p in (d.get("pontas") or []) if isinstance(p, (list, tuple)) and len(p) == 2 and p[0] and p[1]][:2]
    if not pontas:
        return erro("Sessão inválida.")
    quando, usuario = agora_sp().strftime("%Y-%m-%d %H:%M:%S"), (req.state.usuario or {}).get("usuario", "")
    with _db_lock, closing(conectar()) as c, c:
        for ip, viz in pontas:
            if d.get("remover"):
                c.execute("DELETE FROM bgp_ack WHERE ip=? AND vizinho=?", (ip, viz))
            else:
                c.execute("INSERT OR REPLACE INTO bgp_ack(ip, vizinho, quando, usuario) VALUES(?,?,?,?)", (ip, viz, quando, usuario))
    _cache_limpar(("homebgp", "bgptudo", "sysdash"))
    alvo = " ⇄ ".join(f"{ip} (neighbor {viz})" for ip, viz in pontas)
    auditar(req, "syslog", "removeu o ACK de uma sessão BGP" if d.get("remover") else "deu ACK em uma sessão BGP", alvo, {})
    return j({"ok": True, "ack": None if d.get("remover") else {"quando": quando, "usuario": usuario}})


def sys_bgp(c, desde, fim, nomes, circuitos, limite=4, n_ev=50, com_ack=False):
    """Visão de BGP: uma linha por ligação (as duas pontas juntas quando identificadas), estado atual,
    tempo down, quedas no período e quedas simultâneas entre ligações diferentes."""
    ref = min(fim, agora_sp())
    ini_h = (desde - timedelta(days=SYS_BGP_HIST_DIAS)).strftime("%Y-%m-%d %H:%M:%S")
    fim_s = fim.strftime("%Y-%m-%d %H:%M:00")
    sess = {}
    with closing(conectar()) as cp:  # regras que extraem o vizinho BGP: usa o índice (regra_id, quando) em vez de varrer tudo
        ids = [r[0] for r in cp.execute("SELECT id FROM syslog_regras WHERE COALESCE(extrair,'') LIKE '%<vizinho>%' OR COALESCE(padrao,'') LIKE '%<vizinho>%'")]
    filtro = f"regra_id IN ({','.join('?' * len(ids))})" if ids else "campos LIKE '%\"vizinho\"%'"
    for r in reversed(c.execute("SELECT id, quando, ip, equipamento, regra, json_extract(campos, '$.vizinho') AS viz, substr(linha, 1, 600) AS linha FROM eventos "
                                f"WHERE {filtro} AND quando >= ? AND quando < ? ORDER BY quando DESC, id DESC LIMIT 200000",
                                (*ids, ini_h, fim_s)).fetchall()):
        nome = r["regra"] or ""
        est = "down" if _RX_DOWN.search(nome) else "up" if _RX_UP.search(nome) else None
        if not est or not r["viz"]:
            continue
        k = (r["ip"], (r["equipamento"] or "").lower(), str(r["viz"]))  # IP + hostname: atrás de NAT/relay vários equipamentos chegam com o mesmo IP
        s = sess.get(k)
        if not s:
            s = sess[k] = {"ip": r["ip"], "viz": str(r["viz"]), "equipamento": r["equipamento"] or nomes.get(r["ip"], ""), "ev": []}
        if not s["ev"] or s["ev"][-1][1] != est:  # ignora repetições (Down, Down)
            s["ev"].append((r["quando"][:19], est, r["id"], r["linha"] or ""))
        if r["equipamento"]:
            s["equipamento"] = r["equipamento"]

    def intervalos(ev):  # períodos down [(ini, fim ou None)]
        out, aberto = [], None
        for q, est, *_ in ev:
            if est == "down" and aberto is None:
                aberto = q
            elif est == "up" and aberto is not None:
                out.append([aberto, q]); aberto = None
        if aberto is not None:
            out.append([aberto, None])
        return out

    ini_s = desde.strftime("%Y-%m-%d %H:%M:%S")
    lista = [s for s in sess.values() if s["ev"]]
    for s in lista:
        s["iv"] = intervalos(s["ev"])
    # só interessa a sessão que caiu no período ou que ainda está down
    lista = [s for s in lista if any((b is None or b >= ini_s) for _a, b in s["iv"])]
    lista.sort(key=lambda s: (s["ip"], s["viz"]))
    usados, ligs = set(), []
    for i, a in enumerate(lista):
        if i in usados:
            continue
        par, motivo = None, ""
        for jx in range(i + 1, len(lista)):
            if jx in usados:
                continue
            m = _bgp_par(a, lista[jx])
            if m:
                par, motivo = jx, m
                break
        pontas = [a] + ([lista[par]] if par is not None else [])
        usados.add(i)
        if par is not None:
            usados.add(par)
        ligs.append({"pontas": pontas, "motivo": motivo})
    out = []
    jan_s = max(1.0, (fim - desde).total_seconds())
    for L in ligs:
        ivs = sorted((iv for p in L["pontas"] for iv in p["iv"]), key=lambda iv: (iv[0], iv[1] or "9999"))  # união dos períodos down das pontas (ainda down = sem fim)
        uni = []
        for a, b in ivs:
            if uni and (uni[-1][1] is None or a <= uni[-1][1]):
                if uni[-1][1] is not None and (b is None or b > uni[-1][1]):
                    uni[-1][1] = b
            else:
                uni.append([a, b])
        ult = uni[-1]
        if ult[1] is None:
            estado, desde_est = "down", ult[0]
        else:
            up_min = (ref - datetime.fromisoformat(ult[1])).total_seconds() / 60
            estado, desde_est = ("estabilizando" if up_min < SYS_BGP_ESTAVEL_MIN else "normalizado"), ult[1]
        no_per = [[max(a, ini_s), b] for a, b in uni if b is None or b >= ini_s]
        down_seg = sum(((datetime.fromisoformat(b) if b else ref) - datetime.fromisoformat(a)).total_seconds() for a, b in no_per)
        quedas = sum(1 for a, _b in uni if a >= ini_s)
        segs = []
        for a, b in no_per:
            x0 = (datetime.fromisoformat(a) - desde).total_seconds() / jan_s
            x1 = ((datetime.fromisoformat(b) if b else ref) - desde).total_seconds() / jan_s
            segs.append([round(max(0, x0) * 100, 2), round(max(0.3, (min(1, x1) - max(0, x0)) * 100), 2), a, b])
        # baldes (estilo página de status): o período dividido em SYS_BGP_BALDES pedaços, com tempo down e quedas de cada um
        nb, t0b = SYS_BGP_BALDES, desde
        passo = (ref - desde).total_seconds() / nb if ref > desde else 1
        baldes = [[0.0, 0] for _ in range(nb)]
        for a, b in no_per:
            ta, tb = datetime.fromisoformat(a), (datetime.fromisoformat(b) if b else ref)
            for k in range(max(0, int((ta - t0b).total_seconds() // passo)), min(nb, int((tb - t0b).total_seconds() // passo) + 1)):
                bi, bf = t0b + timedelta(seconds=k * passo), t0b + timedelta(seconds=(k + 1) * passo)
                baldes[k][0] += max(0.0, (min(tb, bf) - max(ta, bi)).total_seconds())
        for a, _b in uni:
            if a >= ini_s:
                k = int((datetime.fromisoformat(a) - t0b).total_seconds() // passo)
                if 0 <= k < nb:
                    baldes[k][1] += 1
        bl = [[round(min(1.0, v / passo), 3), q, round(v), (t0b + timedelta(seconds=k * passo)).strftime("%Y-%m-%d %H:%M:%S"),
               (t0b + timedelta(seconds=(k + 1) * passo)).strftime("%Y-%m-%d %H:%M:%S")] for k, (v, q) in enumerate(baldes)]
        pts = []
        for p in L["pontas"]:
            ci = syslog_impacto({"ip": p["ip"], "campos": {"vizinho": p["viz"]}}, circuitos)
            pts.append({"ip": p["ip"], "equipamento": p["equipamento"] or nomes.get(p["ip"], ""), "vizinho": p["viz"],
                        "vizinho_nome": nomes.get(p["viz"], ""), "estado": p["ev"][-1][1], "desde": p["ev"][-1][0],
                        "circuito": f"{ci['grupo']} · {ci['nome']}" if ci else "",
                        "eventos": [{"quando": q, "estado": e, "id": i, "linha": ln} for q, e, i, ln in p["ev"] if q >= min(ini_s, ult[0])][-n_ev:]})
        rede = ""
        if len(pts) == 2 and L["motivo"].startswith("mesma sub-rede"):
            import ipaddress
            try:
                rede = str(ipaddress.ip_network(f"{pts[0]['vizinho']}/{L['motivo'].rsplit('/', 1)[1]}", strict=False))
            except ValueError:
                rede = ""
        ult_down = max((q for p in L["pontas"] for q, e, *_ in p["ev"] if e == "down"), default="")
        out.append({"ultimo_down": ult_down, "pontas": pts, "motivo": L["motivo"], "rede": rede, "estado": estado, "desde": desde_est, "inicio_ultima": ult[0],
                    "fim_ultima": ult[1], "quedas": quedas, "down_seg": round(down_seg), "segs": segs, "baldes": bl,
                    "inicios": [a for a, _b in uni if a >= ini_s]})
    # quedas simultâneas: ligações diferentes que caíram a até 2 min uma da outra
    for x in out:
        t0 = datetime.fromisoformat(x["inicio_ultima"])
        juntos = [y for y in out if y is not x and any(abs((datetime.fromisoformat(a) - t0).total_seconds()) <= SYS_BGP_JUNTO_SEG for a in y["inicios"])]
        x["juntos"] = [(y["pontas"][0]["equipamento"] or y["pontas"][0]["ip"]) + (" ⇄ " + (y["pontas"][1]["equipamento"] or y["pontas"][1]["ip"]) if len(y["pontas"]) > 1
                       else " → " + (y["pontas"][0]["vizinho_nome"] or y["pontas"][0]["vizinho"])) for y in juntos][:20]
        x["juntos_n"] = len(juntos)
    for x in out:
        x.pop("inicios")
    acks = bgp_acks()  # ACK vale até a próxima queda: some só se o ACK for depois do início da última queda
    for x in out:
        ak = [acks[(p["ip"], p["vizinho"])] for p in x["pontas"] if (p["ip"], p["vizinho"]) in acks]
        ak = max(ak, key=lambda a: a["quando"]) if ak else None
        x["ack"] = ak if ak and ak["quando"] >= max(x["inicio_ultima"], x["ultimo_down"]) else None
    com, out = [x for x in out if x["ack"]], [x for x in out if not x["ack"]]
    ordem = {"down": 0, "estabilizando": 1, "normalizado": 2}
    out.sort(key=lambda x: x["desde"], reverse=True)  # mais recente primeiro dentro de cada estado
    out.sort(key=lambda x: ordem[x["estado"]])
    com.sort(key=lambda x: x["ack"]["quando"], reverse=True)
    lista = out + com if com_ack else [x for x in out if x["estado"] != "normalizado"]  # card: só o que está down ou estabilizando
    return {"ligacoes": lista[:limite], "total": len(out), "todas": len(out) + len(com), "ack": len(com), "down": sum(1 for x in out if x["estado"] == "down"),
            "estabilizando": sum(1 for x in out if x["estado"] == "estabilizando"), "normalizado": sum(1 for x in out if x["estado"] == "normalizado"),
            "quedas": sum(x["quedas"] for x in out), "estavel_min": SYS_BGP_ESTAVEL_MIN, "junto_seg": SYS_BGP_JUNTO_SEG,
            "periodo": [desde.strftime("%Y-%m-%d %H:%M:%S"), ref.strftime("%Y-%m-%d %H:%M:%S")]}


def _sys_extras(c, d, desde, fim, circuitos, nomes, total, ev_n):
    agora_dt = agora_sp()
    span = fim - desde
    p_de, p_ate = desde - span, desde
    ini_m, fim_m = desde.strftime("%Y-%m-%d %H:%M"), fim.strftime("%Y-%m-%d %H:%M")
    ini_s, fim_s = desde.strftime("%Y-%m-%d %H:%M:%S"), fim.strftime("%Y-%m-%d %H:%M:00")
    pi_s, pf_s = p_de.strftime("%Y-%m-%d %H:%M:%S"), p_ate.strftime("%Y-%m-%d %H:%M:%S")
    # série por severidade da mensagem (crítico, alto, médio, informativo) no mesmo passo da série principal
    passo = d["passo"]
    sev_b = {}
    for r in c.execute("SELECT minuto, sev, SUM(n) AS n FROM minutos WHERE minuto >= ? AND minuto < ? GROUP BY minuto, sev", (ini_m, fim_m)):
        t = datetime.fromisoformat(r["minuto"])
        b = (t - timedelta(minutes=(t.hour * 60 + t.minute) % passo)).strftime("%Y-%m-%d %H:%M")
        v = sev_b.setdefault(b, [0, 0, 0, 0])
        v[_sys_sev_grupo(r["sev"])] += r["n"]
    for x in d["serie"]:
        x.append(sev_b.get(x[0], [0, 0, 0, 0]))
    dist = [0, 0, 0, 0]
    for v in sev_b.values():
        for i in range(4):
            dist[i] += v[i]
    d["dist"] = dist
    d["sem_regra"] = max(0, total - sum(ev_n.values()))
    # período anterior (mesmo tamanho) para a variação dos cards
    pm = {r["minuto"]: r["n"] for r in c.execute("SELECT minuto, SUM(n) AS n FROM minutos WHERE minuto >= ? AND minuto < ? GROUP BY minuto",
                                                 (p_de.strftime("%Y-%m-%d %H:%M"), p_ate.strftime("%Y-%m-%d %H:%M")))}
    pev = {r["sev"]: r["n"] for r in c.execute("SELECT sev, COUNT(*) AS n FROM eventos WHERE quando >= ? AND quando < ? GROUP BY sev", (pi_s, pf_s))}
    d["anterior"] = {"total": sum(pm.values()), "pico_min": max(pm.values()) if pm else 0, "eventos": sum(pev.values()), "criticos": pev.get("critico", 0)}
    # mini tendência dos cards (24 baldes)
    nb = 24
    tb = [0] * nb
    secs = max(1.0, span.total_seconds())
    for x in d["serie"]:
        i = int((datetime.fromisoformat(x[0]) - desde).total_seconds() / secs * nb)
        if 0 <= i < nb:
            tb[i] += x[1]
    evb, crb = [0] * nb, [0] * nb
    for r in c.execute("SELECT CAST((julianday(quando) - julianday(?)) * 86400 / ? AS INTEGER) AS i, SUM(sev = 'critico') AS cr, COUNT(*) AS n "
                       "FROM eventos WHERE quando >= ? AND quando < ? GROUP BY i", (ini_s, secs / nb, ini_s, fim_s)):
        if r["i"] is not None and 0 <= r["i"] < nb:
            evb[r["i"]] += r["n"]
            crb[r["i"]] += r["cr"]
    d["trend"] = {"total": tb, "eventos": evb, "criticos": crb}
    ref = min(fim, agora_dt)
    t5 = (ref - timedelta(minutes=5)).strftime("%Y-%m-%d %H:%M")
    n5 = c.execute("SELECT COALESCE(SUM(n),0) FROM minutos WHERE minuto >= ? AND minuto < ?", (t5, ref.strftime("%Y-%m-%d %H:%M"))).fetchone()[0]
    d["kpi"]["taxa_atual"] = round(n5 / 300, 1)
    # equipamentos: ativos x silenciosos (pelo IP)
    eqs = {}
    lim7 = (agora_dt - timedelta(days=7)).strftime("%Y-%m-%d %H:%M:%S")
    for r in c.execute("SELECT host, ip, primeiro, ultimo, n FROM equipamentos WHERE ultimo >= ?", (lim7,)):
        e = eqs.setdefault(r["ip"], {"ip": r["ip"], "host": r["host"], "primeiro": r["primeiro"], "ultimo": r["ultimo"], "n": 0})
        e["n"] += r["n"]
        if (r["ultimo"] or "") > (e["ultimo"] or ""):
            e["ultimo"], e["host"] = r["ultimo"], r["host"] or e["host"]
        if (r["primeiro"] or "9") < (e["primeiro"] or "9"):
            e["primeiro"] = r["primeiro"]
    lim_sil = (agora_dt - timedelta(minutes=SYS_SILENCIO_MIN)).strftime("%Y-%m-%d %H:%M:%S")
    sil = []
    for e in eqs.values():
        if (e["ultimo"] or "") < lim_sil:
            try:
                dias = max(1.0, (datetime.fromisoformat(e["ultimo"][:19]) - datetime.fromisoformat(e["primeiro"][:19])).total_seconds() / 86400)
            except (TypeError, ValueError):
                dias = 1.0
            ci = next((x for x in circuitos if x["ip"] == e["ip"]), None)
            sil.append({"ip": e["ip"], "equipamento": nomes.get(e["ip"]) or e["host"] or "", "ultimo": e["ultimo"], "media_dia": round(e["n"] / dias),
                        "circuito": f"{ci['grupo']} · {ci['nome']}" if ci else ""})
    sil.sort(key=lambda x: x["ultimo"] or "")
    acks = silencio_acks()  # ACK vale enquanto o equipamento não mandar nada depois dele
    for e in sil:
        a = acks.get(e["ip"])
        e["ack"] = a if a and a["quando"] >= (e["ultimo"] or "") else None
    com_ack = [e for e in sil if e["ack"]]
    sil = [e for e in sil if not e["ack"]]
    d["ultima_msg"] = max((e["ultimo"] or "" for e in eqs.values()), default="")
    d["equip"] = {"conhecidos": len(eqs), "ativos": len(eqs) - len(sil) - len(com_ack), "silenciosos": sil[:50], "com_ack": com_ack[:200], "silencio_min": SYS_SILENCIO_MIN}
    # afeta circuitos: agrupado por equipamento + regra + interface/vizinho + circuito
    grp = {}
    for r in c.execute("SELECT * FROM eventos WHERE quando >= ? AND quando < ? AND (sev IN ('critico','alto') OR alerta = 1) ORDER BY quando DESC, id DESC LIMIT 20000",
                       (ini_s, fim_s)):
        e = _sys_ev_dict(r)
        e["equipamento"] = e["equipamento"] or nomes.get(e["ip"], "")
        ci = syslog_impacto(e, circuitos)
        if not ci:
            continue
        tipo, obj = _sys_objeto(e["campos"])
        k = (e["ip"], e["regra_id"], obj or "", ci["id"])
        g = grp.get(k)
        if not g:
            g = grp[k] = {"ip": e["ip"], "equipamento": e["equipamento"], "regra": e["regra"], "regra_id": e["regra_id"], "fabricante": e["fabricante"],
                          "sev": e["sev"], "alerta": bool(e["alerta"]), "campos": e["campos"], "ultimo": e["quando"], "primeiro": e["quando"], "n": 0, "pts": [],
                          "circuito": f"{ci['grupo']} · {ci['nome']} ({ci['papel']})", "circuito_id": ci["id"], "exemplo": e}
        g["n"] += 1
        g["primeiro"] = e["quando"]
        g["pts"].append(e["quando"])
    imp = sorted(grp.values(), key=lambda g: ({"critico": 0, "alto": 1}.get(g["sev"], 2), g["ultimo"]), reverse=False)
    imp.sort(key=lambda g: g["ultimo"], reverse=True)
    imp.sort(key=lambda g: {"critico": 0, "alto": 1}.get(g["sev"], 2))
    for g in imp:
        g["trend"] = _sys_trend(g.pop("pts"), desde, fim, 12)
    d["impacto_g"] = imp[:40]
    d["impacto_total"] = sum(g["n"] for g in imp)
    # marcadores no gráfico: eventos críticos e mudanças de configuração
    marc = []
    for r in c.execute("SELECT quando, regra, ip, equipamento, sev, campos FROM eventos WHERE quando >= ? AND quando < ? AND (sev = 'critico' OR regra LIKE '%config%' OR regra LIKE '%commit%') "
                       "ORDER BY quando DESC LIMIT 80", (ini_s, fim_s)):
        marc.append({"quando": r["quando"], "regra": r["regra"], "equipamento": r["equipamento"] or nomes.get(r["ip"], "") or r["ip"],
                     "tipo": "config" if re.search("config|commit", r["regra"] or "", re.I) else "critico"})
    d["marcadores"] = marc
    # mudanças de configuração + o que aconteceu logo depois no mesmo equipamento
    cfgs = []
    for r in c.execute("SELECT * FROM eventos WHERE quando >= ? AND quando < ? AND (regra LIKE '%config%' OR regra LIKE '%commit%') "
                       "ORDER BY quando DESC LIMIT 30", (ini_s, fim_s)):
        e = _sys_ev_dict(r)
        e["equipamento"] = e["equipamento"] or nomes.get(e["ip"], "")
        t0 = datetime.fromisoformat(e["quando"][:19])
        dep = c.execute("SELECT quando, regra, sev, campos FROM eventos WHERE ip = ? AND quando > ? AND quando <= ? AND sev IN ('critico','alto') "
                        "ORDER BY quando LIMIT 1", (e["ip"], e["quando"], (t0 + timedelta(minutes=10)).strftime("%Y-%m-%d %H:%M:%S"))).fetchone()
        if dep:
            dc = _sys_ev_dict(dep)
            mins = max(0, round((datetime.fromisoformat(dc["quando"][:19]) - t0).total_seconds() / 60))
            e["depois"] = {"quando": dc["quando"], "regra": dc["regra"], "sev": dc["sev"], "min": mins, "campos": dc["campos"]}
        cfgs.append(e)
    d["configs"] = cfgs
    d["bgp"] = sys_bgp(c, desde, fim, nomes, circuitos)
    # flapping (resumo)
    fl = sys_flapping(c, desde, fim, circuitos, nomes, limite=50)
    d["flapping"] = fl[:8]
    d["flapping_n"] = len(fl)
    d["flapping_ativos"] = sum(1 for x in fl if x["ativo"])
    d["flap_cfg"] = {"janela": SYS_FLAP_JANELA_MIN, "min": SYS_FLAP_MIN_QUEDAS}
    # mapa de calor: equipamentos x hora nas últimas 24 h até o fim da janela
    h_ini = (ref - timedelta(hours=23)).replace(minute=0, second=0, microsecond=0)
    horas = [(h_ini + timedelta(hours=i)).strftime("%Y-%m-%d %H") for i in range(24)]
    hm = {}
    for r in c.execute("SELECT ip, substr(minuto, 1, 13) AS h, SUM(n) AS n FROM minutos WHERE minuto >= ? AND minuto < ? GROUP BY ip, h",
                       (h_ini.strftime("%Y-%m-%d %H:%M"), (ref + timedelta(minutes=1)).strftime("%Y-%m-%d %H:%M"))):
        hm.setdefault(r["ip"], {})[r["h"]] = r["n"]
    topo = sorted(hm, key=lambda ip: -sum(hm[ip].values()))[:12]
    d["heat"] = {"horas": [h[11:13] for h in horas], "dias": [h[:10] for h in horas],
                 "linhas": [{"ip": ip, "nome": nomes.get(ip) or next((e["host"] for e in eqs.values() if e["ip"] == ip and e["host"]), ""),
                             "v": [hm[ip].get(h, 0) for h in horas]} for ip in topo]}
    # top com tendência e variação
    def tops(sql_atual, sql_ant, nome_fn, chave):
        atual = list(c.execute(sql_atual[0], sql_atual[1]))
        ant = {r[chave]: r["n"] for r in c.execute(sql_ant[0], sql_ant[1])}
        return atual, ant
    regras = []
    at = list(c.execute("SELECT regra_id, regra, fabricante, COUNT(*) AS n FROM eventos WHERE quando >= ? AND quando < ? GROUP BY regra_id ORDER BY n DESC LIMIT 10", (ini_s, fim_s)))
    an = {r["regra_id"]: r["n"] for r in c.execute("SELECT regra_id, COUNT(*) AS n FROM eventos WHERE quando >= ? AND quando < ? GROUP BY regra_id", (pi_s, pf_s))}
    for r in at:
        bk = [0] * 12
        for x in c.execute("SELECT CAST((julianday(quando) - julianday(?)) * 86400 / ? AS INTEGER) AS i, COUNT(*) AS n FROM eventos "
                           "WHERE regra_id IS ? AND quando >= ? AND quando < ? GROUP BY i", (ini_s, secs / 12, r["regra_id"], ini_s, fim_s)):
            if x["i"] is not None and 0 <= x["i"] < 12:
                bk[x["i"]] += x["n"]
        regras.append({"nome": f"{r['regra']} · {r['fabricante']}", "n": r["n"], "ant": an.get(r["regra_id"], 0), "trend": bk})
    ips = []
    at = list(c.execute("SELECT ip, SUM(n) AS n FROM minutos WHERE minuto >= ? AND minuto < ? GROUP BY ip ORDER BY n DESC LIMIT 10", (ini_m, fim_m)))
    an = {r["ip"]: r["n"] for r in c.execute("SELECT ip, SUM(n) AS n FROM minutos WHERE minuto >= ? AND minuto < ? GROUP BY ip",
                                             (p_de.strftime("%Y-%m-%d %H:%M"), p_ate.strftime("%Y-%m-%d %H:%M")))}
    for r in at:
        bk = [0] * 12
        for x in c.execute("SELECT minuto, SUM(n) AS n FROM minutos WHERE ip = ? AND minuto >= ? AND minuto < ? GROUP BY minuto", (r["ip"], ini_m, fim_m)):
            i = int((datetime.fromisoformat(x["minuto"]) - desde).total_seconds() / secs * 12)
            if 0 <= i < 12:
                bk[i] += x["n"]
        ips.append({"nome": f"{nomes.get(r['ip']) + ' · ' if nomes.get(r['ip']) else ''}{r['ip']}", "n": r["n"], "ant": an.get(r["ip"], 0), "trend": bk})
    itfs, ian = {}, {}
    for r in c.execute("SELECT ip, MAX(equipamento) AS equipamento, json_extract(campos, '$.interface') AS itf, "
                       "CAST((julianday(quando) - julianday(?)) * 86400 / ? AS INTEGER) AS i, COUNT(*) AS n FROM eventos "
                       "WHERE quando >= ? AND quando < ? AND campos LIKE '%\"interface\"%' GROUP BY ip, itf, i", (ini_s, secs / 12, ini_s, fim_s)):
        k = (r["ip"], _if_norm(r["itf"]))
        x = itfs.setdefault(k, {"nome": f"{r['equipamento'] or nomes.get(r['ip']) or r['ip']} · {r['itf']}", "n": 0, "trend": [0] * 12})
        x["n"] += r["n"]
        if r["i"] is not None and 0 <= r["i"] < 12:
            x["trend"][r["i"]] += r["n"]
    for r in c.execute("SELECT ip, json_extract(campos, '$.interface') AS itf, COUNT(*) AS n FROM eventos "
                       "WHERE quando >= ? AND quando < ? AND campos LIKE '%\"interface\"%' GROUP BY ip, itf", (pi_s, pf_s)):
        k = (r["ip"], _if_norm(r["itf"]))
        ian[k] = ian.get(k, 0) + r["n"]
    itl = sorted(itfs.items(), key=lambda kv: -kv[1]["n"])[:10]
    d["tops"] = {"regras": regras, "equipamentos": ips,
                 "interfaces": [{"nome": v["nome"], "n": v["n"], "ant": ian.get(k, 0), "trend": v["trend"]} for k, v in itl]}
    # eventos agrupados (mesmo equipamento, regra e campos)
    eg = []
    for r in c.execute("SELECT ip, MAX(equipamento) AS equipamento, regra_id, regra, fabricante, sev, MAX(alerta) AS alerta, campos, COUNT(*) AS n, "
                       "MIN(quando) AS primeiro, MAX(quando) AS ultimo, MAX(id) AS id FROM eventos WHERE quando >= ? AND quando < ? "
                       "GROUP BY ip, regra_id, campos ORDER BY ultimo DESC LIMIT 1000", (ini_s, fim_s)):
        e = _sys_ev_dict(r)
        e["equipamento"] = e["equipamento"] or nomes.get(e["ip"], "")
        e["alerta"] = bool(e["alerta"])
        ci = syslog_impacto(e, circuitos) if (e["sev"] in ("critico", "alto") or e["alerta"]) else None
        e["circuito"] = f"{ci['grupo']} · {ci['nome']}" if ci else ""
        eg.append(e)
    linhas = {}
    ids = [e["id"] for e in eg]
    for i in range(0, len(ids), 500):
        lote = ids[i:i + 500]
        linhas.update({r["id"]: r["linha"] for r in c.execute(f"SELECT id, linha FROM eventos WHERE id IN ({','.join('?' * len(lote))})", lote)})
    for e in eg:
        e["linha"] = linhas.get(e["id"], "")
        e["quando"] = e["ultimo"]
    d["eventos_g"] = eg
    d["ev_sev"] = ev_n
    d["origem"] = "Local + Graylog" if (cfg().get("graylog_importar") == "1" and gl_config().get("url")) else "Local"


async def syslog_flapping(req):
    q = req.query_params
    try:
        if q.get("de") and q.get("ate"):
            de, ate = datetime.strptime(q["de"], "%Y-%m-%d %H:%M"), datetime.strptime(q["ate"], "%Y-%m-%d %H:%M")
        else:
            m = max(5, min(int(q.get("minutos") or 1440), 44640))
            ate = agora_sp() + timedelta(minutes=1)
            de = ate - timedelta(minutes=m)
    except ValueError:
        return erro("Período inválido. Use AAAA-MM-DD HH:MM.")
    if ate <= de or ate - de > timedelta(days=31):
        return erro("Escolha um período de até 31 dias.")

    def rodar():
        c = syslog_db()
        if not c:
            return {"ok": True, "itens": [], "de": de.strftime("%Y-%m-%d %H:%M"), "ate": ate.strftime("%Y-%m-%d %H:%M")}
        circuitos = _syslog_circuitos()
        nomes = {x["ip"]: x["equipamento"] for x in circuitos if x["equipamento"]}
        with closing(c):
            itens = sys_flapping(c, de, ate, circuitos, nomes, limite=300, com_eventos=True)
        return {"ok": True, "itens": itens, "de": de.strftime("%Y-%m-%d %H:%M"), "ate": ate.strftime("%Y-%m-%d %H:%M"),
                "janela": SYS_FLAP_JANELA_MIN, "min": SYS_FLAP_MIN_QUEDAS}
    rel = not (q.get("de") and q.get("ate"))
    chave = ("flap", q.get("minutos") or "1440") if rel else ("flap", q.get("de"), q.get("ate"))
    return j(await run_in_threadpool(cache_curto, chave, 20 if rel else 60, rodar))


# cache curto compartilhado: 10 pessoas abrindo o mesmo dashboard = 1 consulta (as outras esperam a primeira e reaproveitam)
_cache_dash, _cache_dash_lk, _cache_dash_lk_g = {}, {}, threading.Lock()


def cache_curto(chave, ttl, fn):
    with _cache_dash_lk_g:
        lk = _cache_dash_lk.setdefault(chave, threading.Lock())
        x = _cache_dash.get(chave)
        if x and time.time() - x[0] < ttl:
            return x[1]
    with lk:
        x = _cache_dash.get(chave)
        if x and time.time() - x[0] < ttl:
            return x[1]
        v = fn()
        with _cache_dash_lk_g:
            _cache_dash[chave] = (time.time(), v)
            if len(_cache_dash) > 200:  # limpa as entradas mais antigas
                for k in sorted(_cache_dash, key=lambda k: _cache_dash[k][0])[:100]:
                    _cache_dash.pop(k, None)
                    _cache_dash_lk.pop(k, None)
        return v


async def syslog_dashboard(req):
    try:
        horas = int(req.query_params.get("horas") or 6)
    except ValueError:
        horas = 6
    horas = horas if horas in (1, 6, 24, 168) else 6
    try:  # janelas curtas: minutos=5, 15 ou 30 (ou os mesmos valores das horas em minutos)
        m = int(req.query_params.get("minutos") or 0)
    except ValueError:
        m = 0
    if 1 <= m <= 44640:  # qualquer janela relativa até 31 dias (seletor de período)
        horas = m / 60
    de = ate = None
    if req.query_params.get("de") and req.query_params.get("ate"):
        try:
            de = datetime.strptime(req.query_params["de"], "%Y-%m-%d %H:%M")
            ate = datetime.strptime(req.query_params["ate"], "%Y-%m-%d %H:%M")
        except ValueError:
            return j({"ok": False, "erro": "Período inválido. Use AAAA-MM-DD HH:MM."}, 400)
        if ate - de < timedelta(minutes=2) or ate - de > timedelta(days=31):
            return j({"ok": False, "erro": "Escolha um período entre 2 minutos e 31 dias."}, 400)
    chave = ("sysdash", horas, de and de.isoformat(), ate and ate.isoformat())
    return j(await run_in_threadpool(cache_curto, chave, 60 if de else 20, lambda: _syslog_dashboard(horas, de, ate)))


SYS_BGP_TELA_MAX = 2000  # "Ver todas": lista completa numa tela própria


def _syslog_bgp_tudo(desde, fim):
    c = syslog_db()
    if not c:
        return {"ok": True, "bgp": None}
    circ = _syslog_circuitos()
    nomes = {x["ip"]: x["equipamento"] for x in circ if x["equipamento"]}
    with closing(c):
        return {"ok": True, "bgp": sys_bgp(c, desde, fim, nomes, circ, limite=SYS_BGP_TELA_MAX, n_ev=20, com_ack=True)}


async def syslog_bgp(req):
    """Todas as sessões BGP do período (tela "Ver todas"). Período: dias=1|7|30 (Home) ou minutos / de+ate (dashboard de syslog)."""
    q = req.query_params
    agora_dt = agora_sp()
    try:
        if q.get("tudo"):  # desde o evento mais antigo guardado no syslog
            fim = agora_dt + timedelta(minutes=1)
            desde = fim - timedelta(days=365)
            c = syslog_db()
            if c:
                with closing(c):
                    m = c.execute("SELECT MIN(quando) FROM eventos").fetchone()[0]
                if m:
                    desde = datetime.fromisoformat(m[:19]).replace(second=0) - timedelta(minutes=1)
        elif q.get("dias"):
            dias = int(q["dias"]) if q["dias"] in ("1", "7", "30") else 7
            desde = (agora_dt - timedelta(days=dias - 1)).replace(hour=0, minute=0, second=0, microsecond=0)
            fim = agora_dt + timedelta(minutes=1)
        elif q.get("de") and q.get("ate"):
            desde = datetime.strptime(q["de"], "%Y-%m-%d %H:%M")
            fim = min(datetime.strptime(q["ate"], "%Y-%m-%d %H:%M"), agora_dt + timedelta(minutes=1))
        else:
            m = max(1, min(44640, int(q.get("minutos") or 360)))
            desde, fim = agora_dt - timedelta(minutes=m), agora_dt + timedelta(minutes=1)
    except ValueError:
        return j({"ok": False, "erro": "Período inválido."}, 400)
    if (fim - desde > timedelta(days=31) and not q.get("tudo")) or fim <= desde:
        return j({"ok": False, "erro": "Escolha um período de até 31 dias."}, 400)
    chave = ("bgptudo", desde.strftime("%Y-%m-%d %H:%M"), fim.strftime("%Y-%m-%d %H:%M"))
    return j(await run_in_threadpool(cache_curto, chave, 30, lambda: _syslog_bgp_tudo(desde, fim)))


def _syslog_eventos(de, ate, limite=500, regra_id=None, regras=None, regra_ids=None):
    c = syslog_db()
    if not c:
        return {"ok": True, "eventos": [], "total": 0, "mensagens": 0}
    nomes = {x["ip"]: x["equipamento"] for x in _syslog_circuitos() if x["equipamento"]}
    ini_s, fim_s = de.strftime("%Y-%m-%d %H:%M:00"), ate.strftime("%Y-%m-%d %H:%M:00")
    with closing(c):
        filtro, args = ("AND regra_id = ?", [regra_id]) if regra_id else ("", [])
        if regras:
            filtro, args = "AND regra IN (" + ",".join("?" * len(regras)) + ")", list(regras)
        if regra_ids:
            filtro, args = "AND regra_id IN (" + ",".join("?" * len(regra_ids)) + ")", list(regra_ids)
        total = c.execute(f"SELECT COUNT(*) FROM eventos WHERE quando >= ? AND quando < ? {filtro}", [ini_s, fim_s] + args).fetchone()[0]
        msgs = c.execute("SELECT COALESCE(SUM(n), 0) FROM minutos WHERE minuto >= ? AND minuto < ?",
                         (de.strftime("%Y-%m-%d %H:%M"), ate.strftime("%Y-%m-%d %H:%M"))).fetchone()[0]
        evs = []
        ordem = "ORDER BY id DESC" if (regra_id or regras or regra_ids) else "ORDER BY quando, id"  # por regra: mais recentes primeiro
        for r in c.execute(f"SELECT * FROM eventos WHERE quando >= ? AND quando < ? {filtro} {ordem} LIMIT ?", [ini_s, fim_s] + args + [limite]):
            e = dict(r)
            try:
                e["campos"] = json.loads(e["campos"] or "{}")
            except ValueError:
                e["campos"] = {}
            e["equipamento"] = e["equipamento"] or nomes.get(e["ip"], "")
            evs.append(e)
    return {"ok": True, "eventos": evs, "total": total, "mensagens": msgs}


async def syslog_eventos(req):
    try:
        de = datetime.strptime(req.query_params.get("de") or "", "%Y-%m-%d %H:%M")
        ate = datetime.strptime(req.query_params.get("ate") or "", "%Y-%m-%d %H:%M")
    except ValueError:
        return erro("Período inválido. Use AAAA-MM-DD HH:MM.")
    try:
        rid = int(req.query_params.get("regra_id") or 0) or None
    except ValueError:
        return erro("regra_id inválido.")
    regras = [x.strip()[:80] for x in (req.query_params.get("regras") or "").split("|") if x.strip()][:20]
    ids = None
    if req.query_params.get("categoria_id"):
        try:
            cat = int(req.query_params["categoria_id"])
        except ValueError:
            return erro("categoria_id inválido.")
        with closing(conectar()) as cm:
            ids = [r["id"] for r in cm.execute("SELECT id FROM syslog_regras WHERE categoria_id=?", (cat,))]
        if not ids:
            return j({"ok": True, "eventos": [], "total": 0, "mensagens": 0})
    if ate <= de or ate - de > timedelta(days=31 if (rid or regras or ids) else 1):
        return erro("Período inválido.")
    return j(await run_in_threadpool(_syslog_eventos, de, ate, 1000 if (rid or regras or ids) else 500, rid, regras or None, ids))


# ---------------------------------------------------------------- API de syslog (/api/x/syslog/...): leitura por token
SYSLOG_API_ROTAS = {  # slug -> (nome, descrição, parâmetros)
    "consulta": ("Consulta por período (para IA)", "Vasculha os arquivos de syslog de um período (até 7 dias) e devolve TODAS as mensagens, "
                 "não só as que bateram em regra, já separadas em equipamento, severidade, código e texto, mais um resumo do período "
                 "e os eventos que afetaram circuitos. Aceita POST com JSON no corpo (ou GET com os mesmos campos na URL).",
                 "de, ate, equipamento, ip, texto, sev_min, sev, limite, pular, incluir_linha"),
    "eventos": ("Eventos", "Mensagens que bateram em alguma regra, com os campos extraídos (interface, vizinho, usuário...). "
                "Para ler de tempos em tempos sem repetir, guarde o ultimo_id da resposta e mande em depois_id na próxima.",
                "horas, de, ate, sev, regra, ip, equipamento, depois_id, limite"),
    "impacto": ("Impacto nos circuitos", "Eventos críticos, altos ou com alerta que caem em circuitos do Painel de Links "
                "(IP do equipamento + interface ou vizinho BGP cadastrados no circuito).", "horas, de, ate, limite"),
    "resumo": ("Resumo", "Os números do dashboard: total de mensagens, média, pico, regras e equipamentos que mais aparecem e a série por minuto.",
               "horas (1, 6, 24 ou 168)"),
    "bruto": ("Mensagens brutas", "Linhas exatamente como chegaram, inclusive as que não bateram em regra. Lê o arquivo do dia, "
              "por isso exige uma janela de no máximo 60 minutos.", "dia, de, ate (HH:MM), ip, equipamento, q, limite"),
}
SYSLOG_API_MAX = 5000
SYSLOG_SEVS = ("critico", "alto", "medio", "baixo", "info")


def _sx_quando(v):
    v = (v or "").strip().replace("T", " ")
    for f in ("%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M", "%Y-%m-%d"):
        try:
            return datetime.strptime(v[:19], f)
        except ValueError:
            pass
    raise ValueError(f"Data inválida: {v}. Use AAAA-MM-DD HH:MM.")


def _sx_janela(q, horas_padrao=24, horas_max=24 * 31):
    if q.get("de"):
        de = _sx_quando(q.get("de"))
        ate = _sx_quando(q.get("ate")) if q.get("ate") else agora_sp() + timedelta(seconds=1)
    else:
        try:
            h = float(q.get("horas") or horas_padrao)
        except ValueError:
            raise ValueError("horas deve ser um número.")
        h = max(1 / 60, min(h, horas_max))
        ate = agora_sp() + timedelta(seconds=1)
        de = ate - timedelta(hours=h)
    if ate <= de:
        raise ValueError("ate precisa ser depois de de.")
    if ate - de > timedelta(hours=horas_max):
        raise ValueError(f"Janela máxima de {horas_max // 24} dias.")
    return de, ate


def _sx_limite(q, padrao=500, maximo=SYSLOG_API_MAX):
    try:
        return max(1, min(int(q.get("limite") or padrao), maximo))
    except ValueError:
        raise ValueError("limite deve ser um número.")


def _sx_evento(r, nomes, circuitos):
    e = dict(r)
    try:
        e["campos"] = json.loads(e["campos"] or "{}")
    except ValueError:
        e["campos"] = {}
    e["equipamento"] = e["equipamento"] or nomes.get(e["ip"], "")
    e["alerta"] = bool(e["alerta"])
    e["circuito"] = None
    if e["sev"] in ("critico", "alto") or e["alerta"]:
        ci = syslog_impacto(e, circuitos)
        if ci:
            e["circuito"] = {"id": ci["id"], "grupo": ci["grupo"], "nome": ci["nome"], "papel": ci["papel"]}
    e.pop("regra_id", None)
    return e


def _sx_eventos(q, so_impacto=False):
    de, ate = _sx_janela(q)
    limite = _sx_limite(q)
    w, a = ["quando >= ?", "quando < ?"], [de.strftime("%Y-%m-%d %H:%M:%S"), ate.strftime("%Y-%m-%d %H:%M:%S")]
    depois = q.get("depois_id")
    if depois:
        try:
            w.append("id > ?"); a.append(int(depois))
        except ValueError:
            raise ValueError("depois_id deve ser um número.")
    if so_impacto:
        w.append("(sev IN ('critico','alto') OR alerta=1)")
    else:
        if q.get("sev"):
            sevs = [x.strip().lower() for x in q.get("sev").split(",") if x.strip()]
            if any(x not in SYSLOG_SEVS for x in sevs):
                raise ValueError("sev aceita: " + ", ".join(SYSLOG_SEVS) + " (separe por vírgula).")
            w.append("sev IN (" + ",".join("?" * len(sevs)) + ")"); a += sevs
        if q.get("regra"):
            w.append("regra LIKE ?"); a.append("%" + q.get("regra").strip()[:80] + "%")
        if q.get("ip"):
            w.append("ip = ?"); a.append(q.get("ip").strip()[:45])
    circuitos = _syslog_circuitos()
    nomes = {x["ip"]: x["equipamento"] for x in circuitos if x["equipamento"]}
    eq = (q.get("equipamento") or "").strip().lower() if not so_impacto else ""
    if eq:  # equipamento pode vir do nome cadastrado no circuito: filtra também pelos IPs com esse nome
        ips_eq = [ip for ip, n in nomes.items() if eq in n.lower()]
        w.append("(LOWER(equipamento) LIKE ?" + (" OR ip IN (" + ",".join("?" * len(ips_eq)) + ")" if ips_eq else "") + ")")
        a += ["%" + eq + "%", *ips_eq]
    ordem = "id ASC" if depois else "id DESC"  # com depois_id: em ordem de chegada, para continuar de onde parou
    c = syslog_db()
    itens, mais = [], False
    if c:
        with closing(c):
            busca = SYSLOG_API_MAX * 4 if so_impacto else limite + 1
            for r in c.execute(f"SELECT * FROM eventos WHERE {' AND '.join(w)} ORDER BY {ordem} LIMIT ?", a + [busca]):
                e = _sx_evento(r, nomes, circuitos)
                if so_impacto and not e["circuito"]:
                    continue
                itens.append(e)
                if len(itens) > limite:
                    break
        mais = len(itens) > limite
        itens = itens[:limite]
    ids = [e["id"] for e in itens]
    return {"ok": True, "de": de.strftime("%Y-%m-%d %H:%M:%S"), "ate": ate.strftime("%Y-%m-%d %H:%M:%S"), "quantidade": len(itens),
            "tem_mais": mais, "ultimo_id": max(ids) if ids else (int(depois) if depois else None), "itens": itens}


def _sx_resumo(q):
    try:
        h = int(q.get("horas") or 24)
    except ValueError:
        raise ValueError("horas aceita 1, 6, 24 ou 168.")
    if h not in (1, 6, 24, 168):
        raise ValueError("horas aceita 1, 6, 24 ou 168.")
    d = _syslog_dashboard(h)
    E = d["estado"]
    return {"ok": True, "horas": h, "gerado": agora(), "coletor": {"ligado": bool(E.get("ligado")), "rodando": bool(E.get("rodando"))},
            "kpi": d["kpi"], "minutos_por_ponto": d["passo"], "top_regras": d["top_regras"], "top_equipamentos": d["top_ips"],
            "impacto": len(d["impacto"]), "serie": [{"inicio": x[0], "mensagens": x[1]} for x in d["serie"]]}


SX_SEV_ORD = {"EMERG": 0, "ALERT": 1, "CRIT": 2, "ERR": 3, "WARN": 4, "NOTICE": 5, "INFO": 6, "DEBUG": 7}
SX_SEV_PT = {"EMERG": "emergência", "ALERT": "alerta", "CRIT": "crítico", "ERR": "erro", "WARN": "aviso", "NOTICE": "notice", "INFO": "info", "DEBUG": "debug"}
SX_SEV_ALIAS = {"emergencia": "EMERG", "emergência": "EMERG", "alerta": "ALERT", "critico": "CRIT", "crítico": "CRIT", "critical": "CRIT",
                "erro": "ERR", "error": "ERR", "aviso": "WARN", "warning": "WARN", "informacao": "INFO", "informação": "INFO"}
SX_LINHA_RE = re.compile(r"^(\d{4}-\d\d-\d\d \d\d:\d\d:\d\d) (\S+) (\S+) (\S+) (.*)$")
SX_HOST_RES = (
    (re.compile(r"^\d+: ([A-Za-z0-9._-]+): \*?[A-Z][a-z]{2} +\d+ [\d:.]+(?: [A-Z]{2,5})?: (.*)$"), "ios"),
    (re.compile(r"^\d+: \*?[A-Z][a-z]{2} +\d+ [\d:.]+(?: [A-Z]{2,5})?: (.*)$"), "ios_sem_host"),
    (re.compile(r"^[A-Z][a-z]{2} +\d+ \d\d:\d\d:\d\d (\S+) ([^\s:\[]+)(?:\[\d+\])?: (.*)$"), "3164"),
    (re.compile(r"^\d \S+ (\S+) (\S+) \S+ \S+ (?:-|\[.*?\]) ?(.*)$"), "5424"),
)
SX_TAG_RES = (re.compile(r"^(%[A-Z0-9_]+-\d-[A-Z0-9_]+): ?(.*)$"), re.compile(r"^([A-Z][A-Z0-9]*_[A-Z0-9_]+): ?(.*)$"))


def _sx_sev(v):
    v = str(v or "").strip()
    if not v:
        return None
    k = SX_SEV_ALIAS.get(v.lower(), v.upper())
    if k not in SX_SEV_ORD:
        raise ValueError("Severidade inválida: " + v + ". Use emerg, alert, crit, err, warn, notice, info ou debug.")
    return k


def _sx_parse(l):
    """Linha crua do arquivo -> campos legíveis (mesma leitura do Log Search)."""
    m = SX_LINHA_RE.match(l)
    if not m:
        return None
    quando, ip, cad, sev, corpo = m.groups()
    host, proc, msg = "", "", corpo
    for rx, tipo in SX_HOST_RES:
        x = rx.match(corpo)
        if not x:
            continue
        if tipo == "ios":
            host, msg = x.group(1), x.group(2)
        elif tipo == "ios_sem_host":
            msg = x.group(1)
        else:
            host, proc, msg = (x.group(1) if x.group(1) != "-" else ""), (x.group(2) if x.group(2) != "-" else ""), x.group(3)
        break
    tag = ""
    for rx in SX_TAG_RES:
        x = rx.match(msg)
        if x:
            tag, msg = x.group(1), x.group(2)
            break
    cad = "" if cad == "-" else cad
    return {"quando": quando, "ip": ip, "equipamento": host or cad or ip, "hostname": host, "nome_no_phantom": cad,
            "severidade": SX_SEV_PT.get(sev, sev.lower()), "sev": sev, "codigo": tag, "processo": proc, "mensagem": msg}


def _sx_abrir_dia(dia):
    base = SYSLOG_DIR / "bruto"
    arq, gz = base / f"syslog-{dia}.log", base / f"syslog-{dia}.log.gz"
    if arq.exists():
        return open(arq, "rb"), True
    if gz.exists():
        return gzip.open(gz, "rb"), False
    return None, False


def _sx_posicionar(f, de_s):
    """Arquivo do dia em ordem de chegada: busca binária pelo primeiro trecho com horário >= de (só .log sem compressão)."""
    f.seek(0, os.SEEK_END)
    lo, hi = 0, f.tell()
    alvo = de_s.encode()
    while hi - lo > 65536:
        meio = (lo + hi) // 2
        f.seek(meio)
        f.readline()
        l = f.readline()
        if not l or l[:19] >= alvo:
            hi = meio
        else:
            lo = meio
    f.seek(lo)
    if lo:
        f.readline()


def _sx_consulta(q, tempo_max=25):
    def g(k, d=""):
        v = q.get(k, d)
        return v if v is not None else d
    agora_dt = agora_sp()
    de = _sx_quando(str(g("de"))) if g("de") else agora_dt - timedelta(hours=1)
    ate = _sx_quando(str(g("ate"))) if g("ate") else agora_dt
    if len(str(g("ate"))) == 16:  # "AAAA-MM-DD HH:MM" no ate inclui o minuto inteiro
        ate = ate.replace(second=59)
    if ate < de:
        raise ValueError("ate precisa ser depois de de.")
    if ate - de > timedelta(days=7):
        raise ValueError("Período máximo de 7 dias por consulta. Divida em partes.")
    try:
        limite = int(g("limite") or 0)
        limite = SYSLOG_API_MAX if limite > SYSLOG_API_MAX else (limite if limite > 0 else 1000)  # 0 ou vazio = padrão
        pular = max(0, int(g("pular") or 0))
    except (TypeError, ValueError):
        raise ValueError("limite e pular devem ser números.")
    eq = str(g("equipamento")).strip().lower()
    ip = str(g("ip")).strip()
    textos = g("texto")
    textos = [str(t).strip().lower() for t in (textos if isinstance(textos, list) else [textos]) if str(t).strip()]
    sev_min = _sx_sev(g("sev_min"))
    sevs = g("sev")
    sevs = {_sx_sev(x) for x in (sevs if isinstance(sevs, list) else str(sevs).split(",")) if str(x).strip()}
    linha_tb = str(g("incluir_linha")).lower() in ("1", "true", "sim", "yes")
    de_s, ate_s = de.strftime("%Y-%m-%d %H:%M:%S"), ate.strftime("%Y-%m-%d %H:%M:%S")
    t0, lidas, total, itens, parcial = time.time(), 0, 0, [], ""
    por_eq, por_sev, por_cod = {}, {}, {}
    pulados = 0
    dia = de.date()
    while dia <= ate.date() and not parcial:
        f, plano = _sx_abrir_dia(dia.strftime("%Y-%m-%d"))
        dia += timedelta(days=1)
        if not f:
            continue
        with f:
            if plano and de_s[:10] == (dia - timedelta(days=1)).strftime("%Y-%m-%d"):
                _sx_posicionar(f, de_s)
            for raw in f:
                lidas += 1
                if lidas % 50000 == 0 and time.time() - t0 > tempo_max:
                    parcial = f"Parei de ler depois de {tempo_max} s (período grande demais). O resumo e as mensagens valem até {itens[-1]['quando'] if itens else de_s}; peça um período menor."
                    break
                ts = raw[:19].decode("ascii", "replace")
                if ts < de_s:
                    continue
                if ts > ate_s:
                    break
                l = raw.decode("utf-8", "replace").rstrip("\n")
                if ip and l[20:20 + len(ip) + 1] != ip + " ":
                    continue
                if textos:
                    ll = l.lower()
                    if not all(t in ll for t in textos):
                        continue
                p = _sx_parse(l)
                if not p:
                    continue
                if eq and eq not in p["equipamento"].lower() and eq not in p["nome_no_phantom"].lower():
                    continue
                if sev_min and SX_SEV_ORD.get(p["sev"], 6) > SX_SEV_ORD[sev_min]:
                    continue
                if sevs and p["sev"] not in sevs:
                    continue
                if pular and pulados < pular and ts == de_s:  # continuação: pula o que já veio nesse mesmo segundo
                    pulados += 1
                    continue
                total += 1
                por_eq[p["equipamento"]] = por_eq.get(p["equipamento"], 0) + 1
                por_sev[p["severidade"]] = por_sev.get(p["severidade"], 0) + 1
                if p["codigo"]:
                    por_cod[p["codigo"]] = por_cod.get(p["codigo"], 0) + 1
                if len(itens) < limite:
                    p.pop("sev")
                    if linha_tb:
                        p["linha"] = l
                    itens.append(p)
    mais = total > len(itens)
    cont = None
    if mais and itens:
        ult = itens[-1]["quando"]
        cont = {"de": ult, "ate": ate_s, "pular": sum(1 for x in itens if x["quando"] == ult) + (pular if ult == de_s else 0)}
    # eventos de regra que afetaram circuitos no período (contexto para a IA)
    impacto = []
    try:
        imp = _sx_eventos({"de": de_s, "ate": (ate + timedelta(seconds=1)).strftime("%Y-%m-%d %H:%M:%S"), "limite": "100"}, True)
        impacto = [{"quando": e["quando"], "equipamento": e["equipamento"] or e["ip"], "regra": e["regra"], "severidade": e["sev"],
                    "campos": e["campos"], "circuito": e["circuito"]} for e in imp["itens"]]
    except ValueError:
        pass
    top = lambda d, n: [{"nome": k, "mensagens": v} for k, v in sorted(d.items(), key=lambda x: -x[1])[:n]]
    return {"ok": True, "de": de_s, "ate": ate_s, "filtros": {k: v for k, v in {"equipamento": eq, "ip": ip, "texto": textos, "sev_min": sev_min,
                                                                              "sev": sorted(sevs)}.items() if v},
            "quantidade": len(itens), "total_no_periodo": total, "tem_mais": mais, "continuar": cont, "aviso": parcial,
            "resumo": {"por_equipamento": top(por_eq, 50), "por_severidade": top(por_sev, 8), "codigos_mais_comuns": top(por_cod, 30),
                       "equipamentos_distintos": len(por_eq)},
            "eventos_que_afetaram_circuitos": impacto, "linhas_lidas": lidas, "segundos": round(time.time() - t0, 2), "mensagens": itens}


def _sx_bruto(q):
    dia = (q.get("dia") or agora_sp().strftime("%Y-%m-%d")).strip()
    if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", dia):
        raise ValueError("dia no formato AAAA-MM-DD.")
    de, ate = (q.get("de") or "").strip(), (q.get("ate") or "").strip()
    if not (re.fullmatch(r"\d{2}:\d{2}", de) and re.fullmatch(r"\d{2}:\d{2}", ate)):
        raise ValueError("Informe de e ate no formato HH:MM (janela de até 60 minutos).")
    m = lambda x: int(x[:2]) * 60 + int(x[3:])
    if not 0 <= m(ate) - m(de) <= 60:
        raise ValueError("A janela entre de e ate precisa ter no máximo 60 minutos, no mesmo dia.")
    ip = (q.get("ip") or "").strip()
    if ip and not re.fullmatch(r"[0-9a-fA-F.:]{3,45}", ip):
        raise ValueError("IP inválido.")
    host = (q.get("equipamento") or "").strip()
    if host and not re.fullmatch(r"[A-Za-z0-9._:-]{1,64}", host):
        raise ValueError("equipamento inválido.")
    r = _syslog_busca(dia, de, ate, ip, (q.get("q") or "").strip()[:200], limite=_sx_limite(q, 500, 2000), tempo_max=20, host=host)
    return {"ok": True, "dia": dia, "de": de, "ate": ate, "quantidade": len(r["linhas"]), "tem_mais": bool(r.get("aviso")) and bool(r["linhas"]),
            "aviso": r.get("aviso", ""), "linhas": r["linhas"]}


async def syslog_api(req):
    """GET/POST /api/x/syslog/<rota>: qualquer token de API ativo (os mesmos do HUB de APIs) ou admin logado (Testar da tela)."""
    slug = req.path_params.get("rota", "")
    if slug not in SYSLOG_API_ROTAS:
        return j({"ok": False, "erro": "Rota de syslog não existe. Use: " + ", ".join("/api/x/syslog/" + k for k in SYSLOG_API_ROTAS)}, 404)
    u = usuario_da_sessao(req.cookies.get(COOKIE))
    if u and u.get("perfil") == "admin":
        quem = None
    else:
        t, err, st = api_token_valido(req)
        if not t:
            return j({"ok": False, "erro": err}, st)
        if cfg().get("syslog_api_ativo", "1") != "1":
            return j({"ok": False, "erro": "A API de syslog está desligada em Syslog › API."}, 403)
        quem = t["nome"]
    q = dict(req.query_params)
    if req.method == "POST":
        if slug != "consulta":
            return j({"ok": False, "erro": "Esta rota é só GET. POST só em /api/x/syslog/consulta."}, 405)
        try:
            b = await req.json()
        except Exception:
            b = None
        if not isinstance(b, dict):
            return j({"ok": False, "erro": 'Mande um JSON no corpo, ex.: {"de": "2026-12-21 19:00", "ate": "2026-12-21 20:00"}.'}, 422)
        q.update(b)
    fn = {"eventos": lambda: _sx_eventos(q), "impacto": lambda: _sx_eventos(q, True), "resumo": lambda: _sx_resumo(q), "bruto": lambda: _sx_bruto(q),
          "consulta": lambda: _gl_consulta(q) if str(q.get("origem") or "").lower() == "graylog" else _sx_consulta(q)}[slug]
    try:
        r = await run_in_threadpool(fn)
    except ValueError as e:
        return j({"ok": False, "erro": str(e)}, 422)
    if quem:  # cada leitura feita por token fica registrada
        auditar(req, "api", "leu syslog pela API", f"/api/x/syslog/{slug}" + (f" · {r['quantidade']} registro(s)" if "quantidade" in r else ""), usuario=quem, origem="token")
    return j(r)


async def syslog_api_config(req):
    if (e := so_admin(req)):
        return erro(e, 403)
    if req.method == "POST":
        d = await corpo(req)
        if (m := await checar_senha(req, d.get("senha", ""))):
            return erro(m, 403)
        if "ativo" in d:
            cfg_salvar({"syslog_api_ativo": "1" if d["ativo"] else "0"})
            auditar(req, "api", ("ligou" if d["ativo"] else "desligou") + " a API de syslog", "")
        if "token_id" in d:
            with _db_lock, closing(conectar()) as c, c:
                t = c.execute("SELECT nome FROM api_tokens WHERE id=? AND ativo=1", (d["token_id"],)).fetchone()
                if not t:
                    return erro("Token não encontrado.", 404)
                c.execute("UPDATE api_tokens SET syslog=? WHERE id=?", (1 if d.get("syslog") else 0, d["token_id"]))
            auditar(req, "api", ("liberou" if d.get("syslog") else "tirou") + " acesso ao syslog do token", t["nome"], sev="aviso")
    with closing(conectar()) as c:
        ts = [_tok_pub(dict(t)) for t in c.execute("SELECT * FROM api_tokens WHERE ativo=1 ORDER BY id DESC")]
    rotas = [{"slug": k, "caminho": "/api/x/syslog/" + k, "nome": v[0], "descricao": v[1], "parametros": v[2]} for k, v in SYSLOG_API_ROTAS.items()]
    return j({"ok": True, "ativo": cfg().get("syslog_api_ativo", "1") == "1", "tokens": ts, "rotas": rotas})


def _syslog_equipamentos():
    """Todos os equipamentos que já mandaram syslog (hostname da mensagem + IP de origem), com o nome do circuito quando houver."""
    c = syslog_db()
    if not c:
        return {"ok": True, "equipamentos": []}
    nomes = {x["ip"]: x["equipamento"] for x in _syslog_circuitos() if x["equipamento"]}
    with closing(c):
        try:
            rows = [dict(r) for r in c.execute("SELECT host, ip, ultimo, n FROM equipamentos ORDER BY ultimo DESC LIMIT 5000")]
        except sqlite3.OperationalError:  # coletor ainda na versão antiga (sem a tabela)
            rows = []
    return {"ok": True, "equipamentos": [{**r, "circuito": nomes.get(r["ip"], "")} for r in rows]}


async def syslog_equipamentos(req):
    return j(await run_in_threadpool(_syslog_equipamentos))


def _syslog_busca(dia, de, ate, ip, q, limite=2000, tempo_max=25, host="", dia_ate=""):
    """Busca no arquivo bruto de um dia ou de uma faixa de dias (dia/de até dia_ate/ate)."""
    base = SYSLOG_DIR / "bruto"
    d0 = datetime.strptime(dia, "%Y-%m-%d")
    d1 = datetime.strptime(dia_ate or dia, "%Y-%m-%d")
    dias = [(d0 + timedelta(days=i)).strftime("%Y-%m-%d") for i in range((d1 - d0).days + 1)]
    arqs = []
    for d in dias:
        a, g = base / f"syslog-{d}.log", base / f"syslog-{d}.log.gz"
        if a.exists() or g.exists():
            arqs.append((d, a if a.exists() else g))
    if not arqs:
        quando = f"do dia {dia[8:10]}/{dia[5:7]}" if len(dias) == 1 else f"de {dia[8:10]}/{dia[5:7]} a {dias[-1][8:10]}/{dias[-1][5:7]}"
        return {"ok": True, "linhas": [], "lidas": 0, "arquivo": "", "aviso": f"Não há arquivo de syslog {quando}."}
    t0, lidas, achou, parou = time.time(), 0, [], ""
    ql = q.lower()
    hl = host.lower()
    marcas = (f" {hl} ", f" {hl}: ") if hl else ()
    ini, fim, passo = _syslog_faixa_serie(dia, de, dia_ate, ate)
    conta = {}
    estado = {"total": 0}
    for d, arq in arqs:
        if parou:
            break
        lidas, parou = _syslog_busca_arq(arq, de if d == dias[0] else "", ate if d == dias[-1] else "", ip, ql, hl, marcas, achou, lidas,
                                         limite, t0, tempo_max, conta, passo, estado)
    if not parou and estado["total"] > limite:
        parou = f"Mostrando as primeiras {limite} de {estado['total']} linhas. Estreite o horário ou o texto."
    nomes = [a.name for _, a in arqs]
    return {"ok": True, "linhas": achou, "lidas": lidas, "arquivo": nomes[0] if len(nomes) == 1 else f"{len(nomes)} arquivos ({nomes[0]} a {nomes[-1]})",
            "segundos": round(time.time() - t0, 2), "aviso": parou, "total": estado["total"], "passo": passo, "serie": _syslog_serie(ini, fim, passo, conta)}


def _syslog_faixa_serie(dia, de, dia_ate, ate):
    """Início, fim e tamanho da barra (min) do gráfico da busca."""
    ini = datetime.strptime(f"{dia} {de or '00:00'}", "%Y-%m-%d %H:%M")
    fim = datetime.strptime(f"{dia_ate or dia} {ate or '23:59'}", "%Y-%m-%d %H:%M")
    span = (fim - ini).total_seconds() / 60
    return ini, fim, 1 if span <= 360 else 5 if span <= 1440 else 60


def _syslog_balde(ts, passo):  # "AAAA-MM-DD HH:MM" -> início da barra
    if passo == 1:
        return ts
    if passo == 60:
        return ts[:14] + "00"
    return ts[:14] + f"{int(ts[14:16]) // passo * passo:02d}"


def _syslog_serie(ini, fim, passo, conta):
    t = datetime.strptime(_syslog_balde(ini.strftime("%Y-%m-%d %H:%M"), passo), "%Y-%m-%d %H:%M")
    out = []
    while t <= fim and len(out) < 2000:
        k = t.strftime("%Y-%m-%d %H:%M")
        out.append([k, conta.get(k, 0)])
        t += timedelta(minutes=passo)
    return out


def _syslog_busca_arq(arq, de, ate, ip, ql, hl, marcas, achou, lidas, limite, t0, tempo_max, conta=None, passo=1, estado=None):
    """Junta até 'limite' linhas e continua contando todas as que batem (para o gráfico) até o fim da faixa."""
    parou = ""
    f = open(arq, "r", encoding="utf-8", errors="replace") if arq.suffix == ".log" else gzip.open(arq, "rt", encoding="utf-8", errors="replace")
    with f:
        for l in f:
            lidas += 1
            if lidas % 50000 == 0 and time.time() - t0 > tempo_max:
                parou = f"Parei depois de {tempo_max} s. Estreite o horário."
                break
            h = l[11:16]
            if de and h < de:
                continue
            if ate and h > ate:
                break  # o arquivo é em ordem de chegada
            if ip and l[20:20 + len(ip) + 1] != ip + " ":
                continue
            if ql or hl:
                ll = l.lower()
                if ql and ql not in ll:
                    continue
                if hl and not any(m in ll for m in marcas):  # hostname na mensagem ou nome do circuito na linha
                    continue
            if estado is not None:
                estado["total"] += 1
                k = _syslog_balde(l[:16], passo)
                conta[k] = conta.get(k, 0) + 1
            if len(achou) < limite:
                achou.append(l.rstrip("\n"))
            elif estado is None:
                parou = f"Máximo de {limite} linhas. Estreite o horário ou o texto."
                break
    return lidas, parou


def _syslog_ultimas(n=200):
    """Últimas n linhas do arquivo de hoje, lidas do fim (não varre o arquivo inteiro)."""
    arq = SYSLOG_DIR / "bruto" / f"syslog-{agora_sp().strftime('%Y-%m-%d')}.log"
    if not arq.exists():
        return {"ok": True, "linhas": [], "arquivo": "", "aviso": "Nada recebido hoje ainda."}
    with open(arq, "rb") as f:
        f.seek(0, os.SEEK_END)
        pos, buf = f.tell(), b""
        while pos > 0 and buf.count(b"\n") <= n:
            tam = min(65536, pos)
            pos -= tam
            f.seek(pos)
            buf = f.read(tam) + buf
    linhas = buf.decode("utf-8", errors="replace").splitlines()
    if pos > 0:
        linhas = linhas[1:]  # a primeira pode ter vindo cortada
    return {"ok": True, "linhas": linhas[-n:], "arquivo": arq.name, "gerado": agora(), "aviso": ""}


async def syslog_ultimas(req):
    try:
        n = max(10, min(int(req.query_params.get("n") or 200), 2000))
    except ValueError:
        n = 200
    return j(await run_in_threadpool(_syslog_ultimas, n))


async def syslog_busca(req):
    q = req.query_params
    dia = q.get("dia") or agora_sp().strftime("%Y-%m-%d")
    if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", dia):
        return erro("Dia inválido.")
    de, ate = (q.get("de") or "").strip(), (q.get("ate") or "").strip()
    for h in (de, ate):
        if h and not re.fullmatch(r"\d{2}:\d{2}", h):
            return erro("Horário no formato HH:MM.")
    ip = (q.get("ip") or "").strip()
    if ip and not re.fullmatch(r"[0-9a-fA-F.:]{3,45}", ip):
        return erro("IP inválido.")
    host = (q.get("host") or "").strip()
    if host and not re.fullmatch(r"[A-Za-z0-9._:-]{1,64}", host):
        return erro("Nome de equipamento inválido.")
    dia_ate = (q.get("dia_ate") or "").strip() or dia
    if (m := _syslog_faixa_dias(dia, de, dia_ate, ate)):
        return erro(m)
    return j(await run_in_threadpool(_syslog_busca, dia, de, ate, ip, (q.get("q") or "").strip()[:200], 2000, 25, host, dia_ate))


def _syslog_faixa_dias(dia, de, dia_ate, ate):
    if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", dia_ate):
        return "Data final inválida."
    try:
        d0, d1 = datetime.strptime(dia, "%Y-%m-%d"), datetime.strptime(dia_ate, "%Y-%m-%d")
    except ValueError:
        return "Data inválida."
    if (d1, ate or "23:59") < (d0, de or "00:00"):
        return "Até precisa ser depois de De."
    if (d1 - d0).days > 30:
        return "No máximo 31 dias por busca."
    return ""


def _syslog_regra_validar(d):
    nome = str(d.get("nome") or "").strip()[:80]
    fab = str(d.get("fabricante") or "Cisco")
    sev = str(d.get("sev") or "medio")
    modo = "qualquer" if d.get("modo") == "qualquer" else "todas"
    extrair = str(d.get("extrair") or "").strip()
    if not nome:
        return None, "Dê um nome para a regra."
    if fab not in ("Cisco", "Juniper", "Todos"):
        return None, "Fabricante inválido."
    if sev not in SYSLOG_SEVS:
        return None, "Severidade inválida."
    conds = d.get("condicoes") or []
    if not isinstance(conds, list) or not conds:
        return None, "Coloque pelo menos uma condição."
    if len(conds) > 20:
        return None, "No máximo 20 condições por regra."
    limpas = []
    for i, c in enumerate(conds, 1):
        if not isinstance(c, dict):
            return None, f"Condição {i} inválida."
        campo, op, chave = str(c.get("campo") or ""), str(c.get("op") or ""), str(c.get("chave") or "").strip()
        vals = c.get("valores") if isinstance(c.get("valores"), list) else [c.get("valor")]
        vals = [str(v).strip() for v in vals if str(v if v is not None else "").strip()]
        if campo not in SX_MOTOR.COND_CAMPOS or op not in SX_MOTOR.COND_OPS:
            return None, f"Condição {i}: campo ou operador inválido."
        if op == "pelo_menos" and campo != "severidade":
            return None, f"Condição {i}: 'pelo menos' só vale para severidade."
        if not vals:
            return None, f"Condição {i}: preencha o valor."
        if len(vals) > 30 or any(len(v) > 500 for v in vals):
            return None, f"Condição {i}: até 30 valores, cada um com até 500 caracteres."
        if campo == "campo" and not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", chave):
            return None, f"Condição {i}: escolha qual campo extraído comparar."
        item = {"campo": campo, "op": op, "valores": vals}
        if campo == "campo":
            item["chave"] = chave
        limpas.append(item)
    if len(extrair) > 500:
        return None, "Extração com até 500 caracteres."
    if any(x["campo"] == "campo" for x in limpas):
        nomes_ext = set(re.findall(r"\(\?<([A-Za-z_][A-Za-z0-9_]*)>", extrair))
        falta = [x["chave"] for x in limpas if x["campo"] == "campo" and x["chave"] not in nomes_ext]
        if falta:
            return None, f"O campo extraído '{falta[0]}' não existe na extração. Use (?<{falta[0]}>...) em 'Extrair da mensagem'."
    hor = d.get("horario") or {}
    if not isinstance(hor, dict):
        hor = {}
    hor = {"modo": hor.get("modo") or "sempre", "dias": hor.get("dias") or [], "de": hor.get("de") or "", "ate": hor.get("ate") or ""}
    try:
        SX_MOTOR.regra_preparar({"condicoes": json.dumps(limpas), "modo": modo, "extrair": extrair, "horario": json.dumps(hor)})
    except re.error as ex:
        return None, f"Expressão regular inválida: {ex}"
    except ValueError as ex:
        return None, str(ex)
    hor_txt = "" if hor["modo"] == "sempre" else json.dumps({"modo": hor["modo"], "dias": sorted({int(x) for x in hor["dias"] if str(x).isdigit()}), "de": hor["de"], "ate": hor["ate"]})
    cat = d.get("categoria_id")
    try:
        cat = int(cat) if cat not in (None, "", 0, "0") else None
    except (TypeError, ValueError):
        return None, "Quadro do dashboard inválido."
    if cat is not None:
        with closing(conectar()) as c:
            if not c.execute("SELECT 1 FROM syslog_categorias WHERE id=?", (cat,)).fetchone():
                return None, "Quadro do dashboard não existe mais."
    return {"categoria_id": cat, "nome": nome, "fabricante": fab, "sev": sev, "alerta": 1 if d.get("alerta") else 0, "modo": modo,
            "condicoes": json.dumps(limpas, ensure_ascii=False), "extrair": extrair, "padrao": extrair, "horario": hor_txt}, None


async def syslog_regras(req):
    with closing(conectar()) as c:
        rs = [dict(r) for r in c.execute("SELECT * FROM syslog_regras ORDER BY fabrica DESC, fabricante, nome")]
    hoje = {}
    s = syslog_db()
    if s:
        with closing(s):
            try:
                hoje = {r["regra_id"]: r["n"] for r in s.execute("SELECT regra_id, COUNT(*) AS n FROM eventos WHERE quando >= ? GROUP BY regra_id",
                                                                (agora_sp().strftime("%Y-%m-%d"),))}
            except sqlite3.Error:
                pass
    for r in rs:
        r["hoje"] = hoje.get(r["id"], 0)
    return j({"ok": True, "regras": rs, "admin": pode(req, "admin"), "categorias": syslog_categorias_lista()})


async def syslog_regra_salvar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    v, e = _syslog_regra_validar(d)
    if e:
        return erro(e)
    rid = d.get("id")
    with _db_lock, closing(conectar()) as c, c:
        if rid:
            if not c.execute("SELECT 1 FROM syslog_regras WHERE id=?", (rid,)).fetchone():
                return erro("Regra não encontrada.", 404)
            c.execute("UPDATE syslog_regras SET nome=?, fabricante=?, padrao=?, sev=?, alerta=?, modo=?, condicoes=?, extrair=?, horario=?, categoria_id=?, alterado=? WHERE id=?",
                      (v["nome"], v["fabricante"], v["padrao"], v["sev"], v["alerta"], v["modo"], v["condicoes"], v["extrair"], v["horario"], v["categoria_id"], agora(), rid))
        else:
            rid = c.execute("INSERT INTO syslog_regras(nome, fabricante, padrao, sev, alerta, ativo, fabrica, criado, modo, condicoes, extrair, horario, categoria_id) "
                            "VALUES(?,?,?,?,?,1,0,?,?,?,?,?,?)",
                            (v["nome"], v["fabricante"], v["padrao"], v["sev"], v["alerta"], agora(), v["modo"], v["condicoes"], v["extrair"], v["horario"], v["categoria_id"])).lastrowid
    auditar(req, "syslog", "editou regra de syslog" if d.get("id") else "criou regra de syslog", v["nome"],
            {"modo": v["modo"], "condicoes": v["condicoes"], "extrair": v["extrair"], "horario": v["horario"], "sev": v["sev"]})
    return j({"ok": True, "id": rid})


async def syslog_regra_ligar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    rid = req.path_params["id"]
    d = await corpo(req)
    with _db_lock, closing(conectar()) as c, c:
        r = c.execute("SELECT nome FROM syslog_regras WHERE id=?", (rid,)).fetchone()
        if not r:
            return erro("Regra não encontrada.", 404)
        c.execute("UPDATE syslog_regras SET ativo=?, alterado=? WHERE id=?", (1 if d.get("ativo") else 0, agora(), rid))
    auditar(req, "syslog", "ligou regra de syslog" if d.get("ativo") else "desligou regra de syslog", r["nome"])
    return j({"ok": True})


async def syslog_regra_apagar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    rid = req.path_params["id"]
    with _db_lock, closing(conectar()) as c, c:
        r = c.execute("SELECT nome, fabrica FROM syslog_regras WHERE id=?", (rid,)).fetchone()
        if not r:
            return erro("Regra não encontrada.", 404)
        c.execute("DELETE FROM syslog_regras WHERE id=?", (rid,))
    auditar(req, "syslog", "apagou regra de syslog", r["nome"])
    return j({"ok": True})


SX_PRI_RE = re.compile(r"^<(\d{1,3})>")


def _syslog_circuitos_fab():
    with closing(conectar()) as c:
        return [{"ip": (r["host"] or "").split(":")[0].strip(), "fabricante": r["fabricante"]} for r in c.execute("SELECT host, fabricante FROM circuitos")]


async def syslog_regra_testar(req):
    """Testa uma regra numa linha: crua (como o equipamento manda) ou copiada do Log Search."""
    d = await corpo(req)
    linha = str(d.get("linha") or "").strip()[:4000]
    ip, nome, sev_sys, corpo_l, pm_fac = "0.0.0.0", "", 6, linha, None
    m = SX_LINHA_RE.match(linha)
    if m:  # linha do arquivo bruto / Log Search
        _, ip, nome, sev_txt, corpo_l = m.groups()
        nome = "" if nome == "-" else nome
        sev_sys = SX_SEV_ORD.get(sev_txt, 6)
    else:
        pm = SX_PRI_RE.match(linha)
        if pm:
            sev_sys, pm_fac, corpo_l = int(pm.group(1)) & 7, int(pm.group(1)) >> 3, linha[pm.end():].lstrip()
    fac = None
    if pm_fac is not None:
        fac = pm_fac
    fab_cad = next((x["fabricante"] for x in _syslog_circuitos_fab() if x["ip"] == ip), "")
    msg = SX_MOTOR.mensagem_campos(corpo_l, ip, nome, sev_sys, fac, fab_cad)
    lido = {"hostname": msg["hostname"][0] or "(nenhum)", "nome": msg["nome"][0] or "(sem cadastro)", "fabricante": msg["fabricante"][0],
            "facility": msg["facility"][0] or "(não veio)", "severidade": msg["severidade"][0], "codigo": msg["codigo"][0] or "(nenhum)"}
    try:
        p = SX_MOTOR.regra_preparar({"condicoes": json.dumps(d.get("condicoes") or []), "modo": d.get("modo"), "extrair": str(d.get("extrair") or ""),
                                     "horario": json.dumps(d.get("horario") or {})})
    except re.error as ex:
        return j({"ok": True, "valido": False, "erro": f"expressão regular inválida: {ex}", "lido": lido})
    except ValueError as ex:
        return j({"ok": True, "valido": False, "erro": str(ex), "lido": lido})
    r = SX_MOTOR.regra_detalhes(p, msg, agora_sp())
    return j({"ok": True, "valido": True, **r, "lido": lido})


def _syslog_regra_simular(d, n):
    """Roda a regra nas últimas n mensagens de hoje (arquivo bruto) e diz quais bateriam."""
    p = SX_MOTOR.regra_preparar({"condicoes": json.dumps(d.get("condicoes") or []), "modo": d.get("modo"), "extrair": str(d.get("extrair") or ""),
                                 "horario": json.dumps(d.get("horario") or {})})
    u = _syslog_ultimas(n)
    fabs = {x["ip"]: x["fabricante"] for x in _syslog_circuitos_fab()}
    bateram, lidas = [], 0
    for l in u["linhas"]:
        m = SX_LINHA_RE.match(l)
        if not m:
            continue
        lidas += 1
        quando, ip, nome, sev_txt, corpo_l = m.groups()
        msg = SX_MOTOR.mensagem_campos(corpo_l, ip, "" if nome == "-" else nome, SX_SEV_ORD.get(sev_txt, 6), None, fabs.get(ip, ""))
        ok, _ = SX_MOTOR.regra_avaliar(p, msg, datetime.strptime(quando, "%Y-%m-%d %H:%M:%S"))
        if ok:
            bateram.append(l)
    prim = SX_LINHA_RE.match(u["linhas"][0]) if u["linhas"] else None
    ult = SX_LINHA_RE.match(u["linhas"][-1]) if u["linhas"] else None
    usa_fac = any(isinstance(c, dict) and c.get("campo") == "facility" for c in (d.get("condicoes") or []))
    return {"ok": True, "lidas": lidas, "bateram": len(bateram), "de": prim.group(1) if prim else "", "ate": ult.group(1) if ult else "",
            "linhas": list(reversed(bateram[-2000:])), "aviso_facility": usa_fac, "aviso": u.get("aviso", "")}


async def syslog_regra_simular(req):
    d = await corpo(req)
    try:
        n = max(100, min(int(d.get("n") or 2000), 20000))
    except (TypeError, ValueError):
        n = 2000
    try:
        return j(await run_in_threadpool(_syslog_regra_simular, d, n))
    except re.error as ex:
        return erro(f"Expressão regular inválida: {ex}")
    except ValueError as ex:
        return erro(str(ex))


async def syslog_rx_config(req):
    if req.method == "GET":
        c = cfg()
        return j({"ok": True, **{k: c[k] for k in CFG_PADRAO if k.startswith("syslog_rx_")}, "porta": SYSLOG_PORTA, "estado": syslog_estado(),
                  "admin": pode(req, "admin")})
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    novos = {}
    try:
        for k, lo, hi in (("syslog_rx_dias_bruto", 1, 365), ("syslog_rx_dias_eventos", 1, 3650), ("syslog_rx_livre_gb", 1, 10000)):
            if k in d:
                v = int(d[k])
                assert lo <= v <= hi
                novos[k] = str(v)
    except (ValueError, AssertionError):
        return erro("Valores de retenção ou disco fora do intervalo.")
    for k in ("syslog_rx_ativo", "syslog_rx_ignorar_phantom"):
        if k in d:
            novos[k] = "1" if d[k] else "0"
    cfg_salvar(novos)
    auditar(req, "syslog", "alterou configuração do syslog", "", novos)
    return j({"ok": True})



# ---------------------------------------------------------------- Graylog: busca de syslog numa ferramenta externa
GL_CAMPOS = ["timestamp", "source", "message", "full_message", "level", "facility", "gl2_remote_ip"]
GL_TAG = re.compile(r"(%[A-Z0-9_]+-\d-[A-Z0-9_]+)|\b([A-Z][A-Z0-9]*_[A-Z0-9_]+):")
GL_LIMITE = 2000


def gl_config():
    c = cfg()
    return {"url": (c.get("graylog_url") or "").strip().rstrip("/"), "streams": [x.strip() for x in (c.get("graylog_streams") or "").split(",") if x.strip()],
            "tls": c.get("graylog_tls", "1") == "1", "token": (os.environ.get("PHANTOM_GRAYLOG_TOKEN") or "").strip()}


def _gl_req(g, caminho, corpo=None, aceita="application/json", timeout=25):
    """Chamada à API do Graylog com o token (Basic token:token). Devolve (status, texto)."""
    if not g["url"] or not g["token"]:
        raise ValueError("Graylog não configurado (URL em Syslog › Configuração e PHANTOM_GRAYLOG_TOKEN no .env).")
    h = {"Accept": aceita, "X-Requested-By": "phantom", "Authorization": "Basic " + base64.b64encode(f"{g['token']}:token".encode()).decode()}
    dados = None
    if corpo is not None:
        dados = json.dumps(corpo).encode()
        h["Content-Type"] = "application/json"
    r = urllib.request.Request(g["url"] + caminho, data=dados, headers=h, method="POST" if corpo is not None else "GET")
    ctx = None if g["tls"] else ssl._create_unverified_context()
    try:
        with urllib.request.urlopen(r, timeout=timeout, context=ctx) as resp:
            return resp.status, resp.read().decode("utf-8", "replace")
    except urllib.error.HTTPError as e:
        return e.code, e.read().decode("utf-8", "replace")[:500]
    except (urllib.error.URLError, OSError) as e:
        raise ValueError(f"Não conectei no Graylog ({g['url']}): {getattr(e, 'reason', e)}")


def _gl_iso(dt):  # horário de São Paulo (sem fuso) -> UTC ISO para o Graylog
    return dt.replace(tzinfo=FUSO).astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%S.000Z")


def _gl_local(ts):  # timestamp do Graylog (UTC ISO) -> horário de São Paulo
    try:
        d = datetime.fromisoformat(str(ts).replace("Z", "+00:00"))
        if d.tzinfo is None:
            d = d.replace(tzinfo=timezone.utc)
        return d.astimezone(FUSO).strftime("%Y-%m-%d %H:%M:%S")
    except ValueError:
        return str(ts)[:19].replace("T", " ")


def _gl_mensagem(row):
    """Linha do Graylog -> campos do Phantom e linha no mesmo formato do arquivo bruto (o Log Search mostra igual)."""
    host = str(row.get("source") or "").strip().rstrip(":")
    try:
        sev = SX_MOTOR.SEV_TXT[int(row.get("level")) & 7]
    except (TypeError, ValueError):
        sev = "INFO"
    ip = str(row.get("gl2_remote_ip") or "").strip() or host or "-"
    msg = str(row.get("message") or "")
    cheio = re.sub(r"^<\d{1,3}>", "", str(row.get("full_message") or "")).strip()
    if cheio:
        corpo = cheio
    else:  # sem a mensagem original: tira o horário e o "host processo[pid]:" do começo
        corpo = re.sub(r"^\*?[A-Z][a-z]{2} +\d+ [\d:.]+(?: [A-Z]{2,5})?: ", "", msg)
        if host:
            corpo = re.sub(r"^" + re.escape(host) + r":? (?:[^\s:\[]+(?:\[\d+\])?: )?", "", corpo)
    corpo = corpo.replace("\r", " ").replace("\n", " ")
    quando = _gl_local(row.get("timestamp"))
    m = GL_TAG.search(corpo)
    return {"quando": quando, "ip": ip, "hostname": host, "severidade": sev.lower(), "codigo": (m.group(1) or m.group(2)) if m else "",
            "mensagem": corpo, "linha": f"{quando} {ip} {host or '-'} {sev} {corpo}"}


def _gl_consulta_bruta(g, de, ate, query, limite):
    """Busca no Graylog: tenta a API de busca (/api/search/messages); se não existir, usa o export (/api/views/search/messages, CSV)."""
    tr = {"type": "absolute", "from": _gl_iso(de), "to": _gl_iso(ate)}
    corpo = {"query": query or "*", "fields": GL_CAMPOS, "size": limite, "from": 0, "timerange": tr, "sort": "timestamp", "sort_order": "desc"}
    if g["streams"]:
        corpo["streams"] = g["streams"]
    st, txt = _gl_req(g, "/api/search/messages", corpo)
    if st == 200:
        try:
            d = json.loads(txt)
        except ValueError:
            raise ValueError("Resposta inesperada do Graylog (não é JSON).")
        cols = [c.get("field") or c.get("name") for c in d.get("schema", [])]
        return [dict(zip(cols, r)) for r in d.get("datarows", [])], "search/messages"
    if st == 401:
        raise ValueError("O Graylog recusou o token (HTTP 401). Confira o PHANTOM_GRAYLOG_TOKEN.")
    if st not in (400, 403, 404, 405):  # 403 aqui pode ser só a API nova sem permissão: tenta o export antes de desistir
        raise ValueError(f"O Graylog respondeu HTTP {st}: {txt[:200]}")
    st1 = st
    corpo = {"query_string": {"type": "elasticsearch", "query_string": query or "*"}, "timerange": tr, "fields_in_order": GL_CAMPOS, "limit": limite}
    if g["streams"]:
        corpo["streams"] = g["streams"]
    st, txt = _gl_req(g, "/api/views/search/messages", corpo, aceita="text/csv")
    if st in (401, 403):
        raise ValueError(f"O Graylog negou a busca (HTTP {st1} em /api/search/messages, HTTP {st} em /api/views/search/messages). "
                         "O token é válido, mas o usuário não pode ler o stream: compartilhe o stream com ele como Viewer.")
    if st != 200:
        raise ValueError(f"O Graylog respondeu HTTP {st} na busca: {txt[:200]}")
    import csv
    linhas = list(csv.DictReader(io.StringIO(txt)))
    linhas.sort(key=lambda r: str(r.get("timestamp") or ""), reverse=True)
    return linhas[:limite], "views/search/messages"


def _gl_query(texto="", equipamento=""):
    partes = []
    if equipamento:
        if not re.fullmatch(r"[A-Za-z0-9._:-]{1,64}", equipamento):
            raise ValueError("Nome de equipamento inválido.")
        e = equipamento.rstrip(":")
        partes.append(f'(source:"{e}" OR source:"{e}:" OR gl2_remote_ip:"{e}")')
    if texto:
        partes.append(f"({texto})")
    return " AND ".join(partes) or "*"


def _gl_busca(dia, de, ate, host, texto, limite=GL_LIMITE, dia_ate=""):
    g = gl_config()
    d0 = datetime.strptime(dia, "%Y-%m-%d")
    d1 = datetime.strptime(dia_ate or dia, "%Y-%m-%d")
    ini = d0.replace(hour=int(de[:2]), minute=int(de[3:5])) if de else d0
    fim = d1.replace(hour=int(ate[:2]), minute=int(ate[3:5]), second=59) if ate else d1.replace(hour=23, minute=59, second=59)
    if fim < ini:
        raise ValueError("Até precisa ser depois de Das.")
    t0 = time.time()
    rows, via = _gl_consulta_bruta(g, ini, fim, _gl_query(texto, host), limite)
    linhas = [_gl_mensagem(r)["linha"] for r in rows]
    _, _, passo = _syslog_faixa_serie(ini.strftime("%Y-%m-%d"), ini.strftime("%H:%M"), fim.strftime("%Y-%m-%d"), fim.strftime("%H:%M"))
    conta = {}
    for l in linhas:
        k = _syslog_balde(l[:16], passo)
        conta[k] = conta.get(k, 0) + 1
    return {"ok": True, "origem": "graylog", "arquivo": "Graylog", "linhas": linhas, "segundos": round(time.time() - t0, 2), "lidas": len(linhas), "api": via,
            "total": len(linhas), "passo": passo, "serie": _syslog_serie(ini.replace(second=0), fim, passo, conta),
            "aviso": f"Mostrando as {limite} mais recentes. Estreite o horário ou a consulta." if len(linhas) >= limite else ""}


def _gl_consulta(q):
    """POST /api/x/syslog/consulta com origem=graylog: mesmo formato de resposta da consulta local."""
    def g_(k, d=""):
        v = q.get(k, d)
        return v if v is not None else d
    agora_dt = agora_sp()
    de = _sx_quando(str(g_("de"))) if g_("de") else agora_dt - timedelta(hours=1)
    ate = _sx_quando(str(g_("ate"))) if g_("ate") else agora_dt
    if len(str(g_("ate"))) == 16:
        ate = ate.replace(second=59)
    if ate < de:
        raise ValueError("ate precisa ser depois de de.")
    if ate - de > timedelta(days=31):
        raise ValueError("Período máximo de 31 dias por consulta no Graylog.")
    try:
        limite = int(g_("limite") or 0)
        limite = SYSLOG_API_MAX if limite > SYSLOG_API_MAX else (limite if limite > 0 else 1000)
    except (TypeError, ValueError):
        raise ValueError("limite deve ser número.")
    textos = g_("texto")
    textos = [str(t).strip() for t in (textos if isinstance(textos, list) else [textos]) if str(t).strip()]
    eq = str(g_("equipamento") or g_("ip") or "").strip()
    t0 = time.time()
    rows, via = _gl_consulta_bruta(gl_config(), de, ate, _gl_query(" AND ".join(f"({t})" for t in textos), eq), limite)
    ms = [_gl_mensagem(r) for r in rows]
    sev_min = _sx_sev(g_("sev_min")) if g_("sev_min") else None
    if sev_min:
        ordem = list(SX_MOTOR.SEV_TXT)
        ms = [m for m in ms if ordem.index(m["severidade"].upper()) <= ordem.index(sev_min)]
    linha_tb = str(g_("incluir_linha")).lower() in ("1", "true", "sim", "yes")
    por_eq, por_sev, por_cod = {}, {}, {}
    for m in ms:
        por_eq[m["hostname"] or m["ip"]] = por_eq.get(m["hostname"] or m["ip"], 0) + 1
        por_sev[m["severidade"]] = por_sev.get(m["severidade"], 0) + 1
        if m["codigo"]:
            por_cod[m["codigo"]] = por_cod.get(m["codigo"], 0) + 1
    itens = [{"quando": m["quando"], "ip": m["ip"], "equipamento": m["hostname"] or m["ip"], "hostname": m["hostname"], "severidade": m["severidade"],
              "codigo": m["codigo"], "mensagem": m["mensagem"], **({"linha": m["linha"]} if linha_tb else {})} for m in ms]
    return {"ok": True, "origem": "graylog", "api_graylog": via, "de": de.strftime("%Y-%m-%d %H:%M:%S"), "ate": ate.strftime("%Y-%m-%d %H:%M:%S"),
            "quantidade": len(itens), "tem_mais": len(rows) >= limite, "segundos": round(time.time() - t0, 2),
            "resumo": {"por_equipamento": dict(sorted(por_eq.items(), key=lambda x: -x[1])), "por_severidade": por_sev,
                       "codigos_mais_comuns": dict(sorted(por_cod.items(), key=lambda x: -x[1])[:20])},
            "mensagens": itens}


async def syslog_graylog(req):
    """GET: situação da integração (todos); POST: salva URL/streams/TLS (admin). O token fica só no .env."""
    if req.method == "GET":
        g, c = gl_config(), cfg()
        est = {}
        sc = syslog_db()
        if sc:
            with closing(sc):
                try:
                    est = {r["chave"]: r["valor"] for r in sc.execute("SELECT * FROM estado WHERE chave LIKE 'gl_%'")}
                except sqlite3.Error:
                    est = {}
        ult = float(est.get("gl_ultima") or 0)
        return j({"ok": True, "ativo": bool(g["url"] and g["token"]), "url": g["url"], "streams": ",".join(g["streams"]), "tls": g["tls"],
                  "token": bool(g["token"]), "admin": pode(req, "admin"), "importar": c.get("graylog_importar") == "1", "filtro": c.get("graylog_filtro", ""),
                  "coletor": c.get("syslog_rx_ativo") == "1", "importadas": int(est.get("gl_importadas") or 0), "erro": est.get("gl_erro", ""),
                  "ultima": datetime.fromtimestamp(ult, FUSO).strftime("%Y-%m-%d %H:%M:%S") if ult else ""})
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    url = str(d.get("url") or "").strip().rstrip("/")
    if url and not re.fullmatch(r"https?://[A-Za-z0-9._:\[\]-]+(?::\d{1,5})?(/[^\s]*)?", url):
        return erro("URL inválida. Exemplo: http://192.168.68.76:9000")
    streams = ",".join(x.strip() for x in str(d.get("streams") or "").split(",") if x.strip())
    if streams and not re.fullmatch(r"[0-9a-fA-F]{24}(,[0-9a-fA-F]{24})*", streams):
        return erro("Stream: use o ID do stream (24 caracteres hexadecimais), separados por vírgula.")
    filtro = str(d.get("filtro") or "").strip()[:500]
    novos = {"graylog_url": url, "graylog_streams": streams, "graylog_tls": "1" if d.get("tls", True) else "0",
             "graylog_importar": "1" if d.get("importar") else "0", "graylog_filtro": filtro}
    cfg_salvar(novos)
    auditar(req, "syslog", "alterou a integração com o Graylog", url, novos)
    return j({"ok": True})


async def syslog_graylog_testar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    g = gl_config()

    def testar():
        st, txt = _gl_req(g, "/api/system", timeout=10)
        if st in (401, 403):
            raise ValueError(f"O Graylog recusou o token (HTTP {st}).")
        if st != 200:
            raise ValueError(f"O Graylog respondeu HTTP {st}.")
        try:
            versao = json.loads(txt).get("version", "")
        except ValueError:
            versao = ""
        agora_dt = agora_sp()
        rows, via = _gl_consulta_bruta(g, agora_dt - timedelta(hours=1), agora_dt, "*", 1)
        return {"ok": True, "versao": versao, "api": via, "amostra": _gl_mensagem(rows[0])["linha"] if rows else ""}
    try:
        return j(await run_in_threadpool(testar))
    except ValueError as e:
        return erro(str(e))


async def syslog_graylog_busca(req):
    q = req.query_params
    dia = q.get("dia") or agora_sp().strftime("%Y-%m-%d")
    if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", dia):
        return erro("Dia inválido.")
    de, ate = (q.get("de") or "").strip(), (q.get("ate") or "").strip()
    for h in (de, ate):
        if h and not re.fullmatch(r"\d{2}:\d{2}", h):
            return erro("Horário no formato HH:MM.")
    try:
        limite = max(1, min(GL_LIMITE, int(q.get("limite") or GL_LIMITE)))
    except ValueError:
        limite = GL_LIMITE
    eq = (q.get("host") or q.get("ip") or "").strip()
    dia_ate = (q.get("dia_ate") or "").strip() or dia
    if (m := _syslog_faixa_dias(dia, de, dia_ate, ate)):
        return erro(m)
    try:
        return j(await run_in_threadpool(_gl_busca, dia, de, ate, eq, (q.get("q") or "").strip()[:500], limite, dia_ate))
    except ValueError as e:
        return erro(str(e))



# ---------------------------------------------------------------- Webhooks (Teams, Slack, Discord ou JSON genérico)
WEBHOOK_FORMATOS = {"teams": "Microsoft Teams (Workflows)", "slack": "Slack / Mattermost", "discord": "Discord", "json": "JSON genérico",
                    "http": "Requisição HTTP personalizada (API REST)"}
WEBHOOK_EVENTOS = {"comutacao": "Comutação de circuitos", "syslog_alerta": "Alertas de regras de syslog",
                   "dns": "DNS: criação, alteração e remoção de registros", "f5": "F5: mudanças aplicadas (criação de objetos)",
                   "login": "Segurança: logins com falha e bloqueios", "danger_zone": "Segurança: comandos barrados pela Danger Zone",
                   "backup": "Backup com falha", "coletor": "Coletor de syslog parado ou disco cheio",
                   "link": "Links: mudança de status (Link Status DOWN / UP)",
                   "cloud": "Cloud: incidentes AWS/Azure/Akamai em regiões ou serviços monitorados"}
_ctx_usuario = contextvars.ContextVar("phantom_usuario", default="")
_webhook_recentes = {}  # (evento, titulo, texto) -> horário, para não repetir a mesma mensagem em 60 s
_fila_webhook = queue.Queue(maxsize=500)
_webhook_estado = {}  # id -> {"quando", "ok", "detalhe"}


def webhook_tabela():
    bgp_ack_tabela()
    with _db_lock, closing(conectar()) as c, c:
        c.execute("CREATE TABLE IF NOT EXISTS webhook_saida(id INTEGER PRIMARY KEY, webhook_id INTEGER NOT NULL, evento TEXT, titulo TEXT, msg TEXT NOT NULL, "
                  "criado TEXT, criado_e REAL, status TEXT NOT NULL DEFAULT 'pendente', tentativas INTEGER NOT NULL DEFAULT 0, proxima REAL NOT NULL DEFAULT 0, "
                  "ultimo TEXT, detalhe TEXT)")
        c.execute("CREATE INDEX IF NOT EXISTS ix_whs_fila ON webhook_saida(webhook_id, status, id)")
        c.execute("CREATE INDEX IF NOT EXISTS ix_whs_criado ON webhook_saida(criado_e)")
        c.execute("CREATE TABLE IF NOT EXISTS webhooks(id INTEGER PRIMARY KEY, nome TEXT NOT NULL, url TEXT NOT NULL, formato TEXT NOT NULL DEFAULT 'teams', "
                  "eventos TEXT NOT NULL DEFAULT '[]', ativo INTEGER NOT NULL DEFAULT 1, criado TEXT)")
        cols = [r[1] for r in c.execute("PRAGMA table_info(webhooks)")]
        if "http" not in cols:
            c.execute("ALTER TABLE webhooks ADD COLUMN http TEXT NOT NULL DEFAULT '{}'")  # requisição HTTP personalizada
        if "entrega" not in cols:
            c.execute("ALTER TABLE webhooks ADD COLUMN entrega TEXT NOT NULL DEFAULT '{}'")  # tentativas, intervalo, aviso de problemas ativos


def webhook_lista(ativos=False):
    with closing(conectar()) as c:
        rs = [dict(r) for r in c.execute("SELECT * FROM webhooks" + (" WHERE ativo=1" if ativos else "") + " ORDER BY nome COLLATE NOCASE")]
    for r in rs:
        try:
            r["eventos"] = json.loads(r["eventos"] or "[]")
        except ValueError:
            r["eventos"] = []
        try:
            r["http"] = json.loads(r.get("http") or "{}")
        except ValueError:
            r["http"] = {}
        try:
            r["entrega"] = wh_entrega_cfg(json.loads(r.get("entrega") or "{}"))
        except ValueError:
            r["entrega"] = wh_entrega_cfg({})
    return rs


def webhook_enfileirar(evento, titulo, texto, sev="info", campos=None):
    """Nunca bloqueia a requisição: só põe na fila; o trabalhador envia para os webhooks que assinam o evento."""
    k, t = (evento, titulo, texto), time.time()
    if t - _webhook_recentes.get(k, 0) < 60:
        return
    _webhook_recentes[k] = t
    if len(_webhook_recentes) > 500:
        for x in [x for x, v in _webhook_recentes.items() if t - v > 60]:
            _webhook_recentes.pop(x, None)
    try:
        _fila_webhook.put_nowait({"evento": evento, "titulo": titulo, "texto": texto, "sev": sev, "campos": campos or {}, "quando": agora()})
    except queue.Full:
        pass


def webhook_corpo(formato, m):
    cor = {"erro": "attention", "aviso": "warning", "info": "accent", "ok": "good"}.get(m["sev"], "accent")
    linhas = [f"{k}: {v}" for k, v in m["campos"].items() if v not in ("", None)]
    if formato == "teams":  # Workflows do Teams: mensagem com Adaptive Card
        card = {"type": "AdaptiveCard", "$schema": "http://adaptivecards.io/schemas/adaptive-card.json", "version": "1.4", "body": [
            {"type": "TextBlock", "text": m["titulo"], "weight": "Bolder", "size": "Medium", "color": cor, "wrap": True},
            {"type": "TextBlock", "text": m["texto"], "wrap": True},
            *([{"type": "FactSet", "facts": [{"title": str(k), "value": str(v)} for k, v in m["campos"].items() if v not in ("", None)]}] if linhas else []),
            {"type": "TextBlock", "text": f"Phantom · {m['quando']}", "isSubtle": True, "size": "Small", "wrap": True}]}
        return {"type": "message", "attachments": [{"contentType": "application/vnd.microsoft.card.adaptive", "contentUrl": None, "content": card}]}
    texto = f"*{m['titulo']}*\n{m['texto']}" + ("\n" + "\n".join(linhas) if linhas else "")
    if formato == "slack":
        return {"text": texto}
    if formato == "discord":
        return webhook_discord(m)
    return {"origem": "phantom", "evento": m["evento"], "titulo": m["titulo"], "texto": m["texto"], "severidade": m["sev"], "quando": m["quando"], "campos": m["campos"]}


# Discord: mensagem em card (embed) com cor pela severidade, categoria, campos em colunas e horário
WEBHOOK_DISCORD_TIPO = {  # evento -> (categoria exibida, ícone, prefixos do título que a categoria já diz)
    "link": ("Link Status", "", ("Link Status ",)), "syslog_alerta": ("Syslog Alert", "", ("Syslog: ",)),
    "comutacao": ("Circuit Switchover", "🔀", ()), "login": ("Security", "🔐", ("Segurança: ",)),
    "danger_zone": ("Danger Zone", "⛔", ("Danger Zone: ",)), "backup": ("Backup", "💾", ()),
    "coletor": ("Syslog Collector", "📡", ("Syslog: ",)), "dns": ("DNS", "🌐", ("DNS: ",)), "f5": ("F5 BIG-IP", "⚖️", ("F5: ",)),
    "teste": ("Webhook Test", "✅", ()), "ativos": ("Active Problems", "⚠️", ()), "cloud": ("Cloud Status", "☁️", ("Cloud: ",)),
}
WEBHOOK_DISCORD_COR = {"erro": 0xF47067, "aviso": 0xF0A35E, "info": 0x4C8DFF, "ok": 0x3FB984}
WEBHOOK_SYSLOG_SEV = {"Crítico": (0xE5534B, "🚨"), "Alto": (0xF0A35E, "🟠"), "Médio": (0xE3C454, "🟡"), "Baixo": (0x4C8DFF, "🔵"), "Info": (0x768390, "⚪")}
WEBHOOK_CAMPO_NOME = {"interface": "Interface", "vizinho": "Vizinho BGP", "fonte": "Fonte", "usuario": "Usuário", "origem": "Origem", "vlan": "VLAN",
                      "ip": "IP", "mac": "MAC", "porta": "Porta", "processo": "Processo", "temperatura": "Temperatura", "sensor": "Sensor"}
WEBHOOK_CAMPO_LONGO = {"Mensagem", "Comando", "Detalhe", "Motivo", "Erro", "Resultado", "Objetos"}
WEBHOOK_CAMPO_ORDEM = ["Site", "Circuito", "Equipamento", "IP", "Interface", "Vizinho BGP", "Severidade", "Regra", "Operadora", "Designação"]


def webhook_discord(m):
    ev, sev, campos = m.get("evento", ""), m.get("sev", "info"), dict(m.get("campos") or {})
    cat, icone, prefixos = WEBHOOK_DISCORD_TIPO.get(ev, ("Phantom", "🔔", ()))
    titulo = m["titulo"]
    for p in prefixos:
        if titulo.startswith(p):
            titulo = titulo[len(p):]
    titulo = titulo[:1].upper() + titulo[1:]
    cor = WEBHOOK_DISCORD_COR.get(sev, 0x4C8DFF)
    descricao = m.get("texto") or ""
    if ev == "link":
        down = "DOWN" in m["titulo"]
        icone, cor = ("🔴", 0xE5534B) if down else ("🟢", 0x3FB984)
        circ = campos.get("Circuito") or ""
        titulo = f"{'DOWN' if down else 'UP'} · {circ}" if circ else titulo
        descricao = f"**{circ}** ({campos.get('Site', '')}) {'parou de responder' if down else 'voltou a responder'}." if circ else descricao
    elif ev == "syslog_alerta":
        cor, icone = WEBHOOK_SYSLOG_SEV.get(campos.get("Severidade", ""), (cor, "📟"))
        if campos.get("Equipamento") or campos.get("IP"):
            hora = descricao.rsplit(" às ", 1)[-1].rstrip(".") if " às " in descricao else ""
            descricao = f"**{campos.get('Equipamento') or campos.get('IP')}**" + (f" · {hora}" if hora else "")
    elif ev == "comutacao" and "falhou" in titulo:
        icone = "⚠️"
    elif ev == "coletor":
        icone = "📡" if sev != "ok" else "✅"
    # campos: nomes legíveis, ordem fixa para os principais, textos longos em bloco de código
    ok_campos = []
    for k, v in campos.items():
        if v in ("", None, "-"):
            continue
        nome = WEBHOOK_CAMPO_NOME.get(str(k), str(k)[:1].upper() + str(k)[1:])
        ok_campos.append((nome, str(v)))
    ordem = {n: i for i, n in enumerate(WEBHOOK_CAMPO_ORDEM)}
    if ev == "syslog_alerta":  # equipamento e regra já estão no título e na descrição
        ok_campos = [c for c in ok_campos if c[0] not in ("Equipamento", "Regra")]
    e_longo = lambda c: c[0] in ("Mensagem", "Comando") or (c[0] in WEBHOOK_CAMPO_LONGO and len(c[1]) > 40)
    curtos = sorted([c for c in ok_campos if not e_longo(c)], key=lambda c: ordem.get(c[0], 99))
    longos = [c for c in ok_campos if e_longo(c)]
    fields = []
    for nome, v in curtos:
        if ev == "link" and nome == "Circuito":
            continue
        inline = len(v) <= 40
        fields.append({"name": nome, "value": (f"`{v}`" if nome in ("IP", "Interface", "Vizinho BGP") else v)[:1024], "inline": inline})
    for nome, v in longos:
        v = v.replace("`", "ˋ")
        fields.append({"name": nome, "value": f"```{v[:1000]}```", "inline": False})
    try:
        ts = datetime.fromisoformat(m["quando"]).replace(tzinfo=FUSO).isoformat()
    except (KeyError, ValueError, TypeError):
        ts = None
    embed = {"author": {"name": f"Phantom · {cat}"}, "title": f"{icone} {titulo}".strip()[:256], "description": descricao[:4000],
             "color": cor, "fields": fields[:25], "footer": {"text": f"Phantom · {m.get('quando', '')}"}}
    if ts:
        embed["timestamp"] = ts
        embed["footer"] = {"text": "Phantom"}
    return {"username": "Phantom", "embeds": [embed], "allowed_mentions": {"parse": []}}


def webhook_exemplos(quem):
    """Mensagens de exemplo de cada tipo (dados fictícios), usadas para ver o visual no destino."""
    return [
        {"evento": "link", "titulo": "Link Status DOWN: Link principal", "texto": "Link principal (Escritório SPCT) parou de responder: BGP Idle.", "sev": "erro",
         "campos": {"Site": "Escritório SPCT", "Circuito": "Link principal", "Operadora": "Vivo · 1 Gbps", "Designação": "SPO/IP/00123",
                    "Equipamento": "SPCT-RTR-01 Gi0/1", "Resultado": "BGP Idle", "Origem": "monitoramento", "Motivo": "Neighbor 200.199.10.1 sem resposta há 3 testes"}},
        {"evento": "link", "titulo": "Link Status UP: Link principal", "texto": "Link principal (Escritório SPCT) voltou a responder.", "sev": "ok",
         "campos": {"Site": "Escritório SPCT", "Circuito": "Link principal", "Operadora": "Vivo · 1 Gbps", "Designação": "SPO/IP/00123",
                    "Equipamento": "SPCT-RTR-01 Gi0/1", "Resultado": "BGP Established", "Origem": "monitoramento"}},
        {"evento": "syslog_alerta", "titulo": "Syslog: BGP Neighbor Down", "texto": "SP4-EDGE-01 às 18:41:52.", "sev": "erro",
         "campos": {"Equipamento": "SP4-EDGE-01", "IP": "10.0.0.1", "Regra": "BGP Neighbor Down", "Severidade": "Crítico", "vizinho": "200.1.1.2",
                    "Mensagem": "%BGP-5-ADJCHANGE: neighbor 200.1.1.2 Down BGP Notification sent"}},
        {"evento": "syslog_alerta", "titulo": "Syslog: Interface Down", "texto": "mx-borda às 18:41:49.", "sev": "erro",
         "campos": {"Equipamento": "mx-borda", "IP": "192.168.48.1", "Regra": "Interface Down", "Severidade": "Alto", "interface": "ge-0/0/1",
                    "Mensagem": "mib2d[5110]: SNMP_TRAP_LINK_DOWN: ifIndex 557, ifAdminStatus up(1), ifOperStatus down(2), ifName ge-0/0/1"}},
        {"evento": "comutacao", "titulo": "Comutação de circuito", "texto": f"{quem} desligou o circuito Link principal (Escritório SPCT).", "sev": "info",
         "campos": {"Circuito": "Link principal", "Grupo": "Escritório SPCT", "Ação": "desligar", "Resultado": "ok", "Operadora": "Vivo",
                    "Equipamento": "SPCT-RTR-01", "Interface": "Gi0/1", "Usuário": quem, "Motivo": "Manutenção programada da operadora"}},
        {"evento": "login", "titulo": "Segurança: Usuário bloqueado", "texto": "Usuário bloqueado: joao.silva.", "sev": "aviso",
         "campos": {"Usuário": "joao.silva", "IP de origem": "10.10.5.20", "Origem": "web", "Detalhe": "5 tentativas de senha incorretas em 2 minutos"}},
        {"evento": "danger_zone", "titulo": "Danger Zone: comando barrado", "texto": "joao.silva tentou usar um comando bloqueado (reload do equipamento).", "sev": "aviso",
         "campos": {"Comando": "reload in 5", "Regra": "reload do equipamento", "Fabricante": "cisco", "Usuário": "joao.silva"}},
        {"evento": "coletor", "titulo": "Syslog: coletor parado", "texto": "O coletor de syslog do Phantom não está recebendo mensagens.", "sev": "erro",
         "campos": {"Porta UDP": "514", "Última mensagem": "há 12 min"}},
    ]


# ---------------------------------------------------------------- Webhook: requisição HTTP personalizada (Dynatrace, ServiceNow, Zabbix, API própria...)
WH_ENV_RX = re.compile(r"\$\{env:([A-Z][A-Z0-9_]{0,60})\}")
WH_ENV_PREFIXO = "PHANTOM_WH_"  # só variáveis com esse prefixo podem ir num cabeçalho (não deixa vazar outras senhas do .env)
WH_VAR_RX = re.compile(r"\$\{([a-z_]+)(?::([^}]{1,60}))?\}")
WH_SEV_NOME = {"erro": "Crítico", "aviso": "Alerta", "info": "Informativo", "ok": "Normalizado"}
WH_HTTP_PADRAO = {"metodo": "POST", "content_type": "application/json", "auth": "nenhuma", "header": "Authorization", "valor": "", "usuario": "", "senha": "", "corpo": ""}


def wh_http_cfg(h):
    h = {**WH_HTTP_PADRAO, **{k: v for k, v in (h or {}).items() if k in WH_HTTP_PADRAO}}
    h["metodo"] = h["metodo"] if h["metodo"] in ("POST", "PUT", "PATCH") else "POST"
    h["auth"] = h["auth"] if h["auth"] in ("nenhuma", "basic", "token") else "nenhuma"
    return h


def wh_env_valor(txt, revelar=True):
    """Troca ${env:PHANTOM_WH_X} pelo valor do .env (ou por uma marca, na prévia)."""
    def tr(mt):
        nome = mt.group(1)
        if not nome.startswith(WH_ENV_PREFIXO):
            raise ValueError(f"Variável {nome} não permitida: use nomes que começam com {WH_ENV_PREFIXO}.")
        v = os.environ.get(nome, "")
        if not revelar:
            return f"<{nome}: {'definida' if v else 'NÃO DEFINIDA no .env'}>"
        if not v:
            raise ValueError(f"A variável {nome} não está definida no .env do Phantom.")
        return v
    return WH_ENV_RX.sub(tr, txt or "")


def wh_vars(m):
    c = {str(k): ("" if v is None else str(v)) for k, v in (m.get("campos") or {}).items()}
    pega = lambda *ks: next((c[k] for k in ks if c.get(k)), "")
    try:
        dt = datetime.fromisoformat(m["quando"]).replace(tzinfo=FUSO)
    except (KeyError, ValueError, TypeError):
        dt = datetime.now(FUSO)
    ev, sev, tit = m.get("evento", ""), m.get("sev", "info"), m.get("titulo", "")
    if ev == "link" and "DOWN" in tit:
        dt_tipo = "AVAILABILITY_EVENT"
    else:
        dt_tipo = {"erro": "ERROR_EVENT", "aviso": "CUSTOM_ALERT"}.get(sev, "CUSTOM_INFO")
    equip = pega("Equipamento")
    return {"titulo": tit, "texto": m.get("texto", ""), "evento": ev, "evento_nome": WEBHOOK_DISCORD_TIPO.get(ev, (ev,))[0],
            "severidade": sev, "severidade_nome": c.get("Severidade") or WH_SEV_NOME.get(sev, sev), "quando": dt.strftime("%Y-%m-%d %H:%M:%S"), "quando_iso": dt.isoformat(),
            "quando_epoch": str(int(dt.timestamp())), "quando_epoch_ms": str(int(dt.timestamp() * 1000)),
            "equipamento": equip.split(" ")[0] if ev == "link" else equip, "ip": pega("IP", "IP de origem"), "interface": pega("interface", "Interface"),
            "vizinho": pega("vizinho", "Vizinho BGP"), "circuito": pega("Circuito"), "site": pega("Site", "Grupo"), "operadora": pega("Operadora"),
            "usuario": pega("Usuário"), "regra": pega("Regra"), "mensagem": pega("Mensagem"), "dt_event_type": dt_tipo, "phantom": "Phantom",
            "_campos": c}


def wh_render(tpl, m, json_escape):
    v = wh_vars(m)
    def tr(mt):
        nome, arg = mt.group(1), mt.group(2)
        if nome == "campos_json":
            return json.dumps(v["_campos"], ensure_ascii=False)
        if nome == "campo":
            val = v["_campos"].get(arg or "", "")
        elif nome in v and nome != "_campos":
            val = v[nome]
        else:
            return mt.group(0)  # desconhecida: deixa como está (ex.: ${env:...} nunca entra no corpo)
        return json.dumps(val, ensure_ascii=False)[1:-1] if json_escape else val
    return WH_VAR_RX.sub(tr, tpl or "")


def wh_http_montar(w, m, revelar=True):
    """Monta (método, cabeçalhos, corpo) da requisição personalizada. Lança ValueError com mensagem clara."""
    h = wh_http_cfg(w.get("http"))
    ct = (h["content_type"] or "application/json").strip()[:100]
    eh_json = "json" in ct.lower()
    tpl = h["corpo"] or json.dumps({"origem": "phantom", "evento": "${evento}", "titulo": "${titulo}", "texto": "${texto}",
                                     "severidade": "${severidade}", "quando": "${quando_iso}"}, ensure_ascii=False)
    if "${env:" in tpl:
        raise ValueError("Variáveis ${env:...} só podem ser usadas na autenticação, não no corpo.")
    corpo_ = wh_render(tpl, m, eh_json)
    if eh_json:
        try:
            json.loads(corpo_)
        except ValueError as ex:
            raise ValueError(f"O corpo não é um JSON válido depois de trocar as variáveis ({ex}).")
    cab = {"Content-Type": ct, "User-Agent": "Phantom", "Accept": "application/json, */*"}
    if h["auth"] == "token":
        nome = (h["header"] or "Authorization").strip()
        if not re.fullmatch(r"[A-Za-z0-9-]{1,60}", nome):
            raise ValueError("Nome do cabeçalho inválido.")
        cab[nome] = wh_env_valor(h["valor"], revelar)
    elif h["auth"] == "basic":
        senha = wh_env_valor(h["senha"], revelar)
        cab["Authorization"] = ("Basic " + base64.b64encode(f"{h['usuario']}:{senha}".encode()).decode()) if revelar else f"Basic <{h['usuario']}:{senha}>"
    return h["metodo"], cab, corpo_


def wh_http_validar(h):
    h = wh_http_cfg(h)
    if len(h["corpo"]) > 20000:
        return None, "O corpo pode ter no máximo 20.000 caracteres."
    if h["auth"] == "token":
        if not WH_ENV_RX.search(h["valor"] or ""):
            return None, f"O valor do cabeçalho precisa usar uma variável do .env, por exemplo: Api-Token ${{env:{WH_ENV_PREFIXO}DYNATRACE}}. Não grave tokens aqui."
    if h["auth"] == "basic":
        if not h["usuario"].strip():
            return None, "Informe o usuário da autenticação Basic."
        if not re.fullmatch(r"\$\{env:[A-Z][A-Z0-9_]{0,60}\}", (h["senha"] or "").strip()):
            return None, f"A senha precisa ser uma variável do .env, por exemplo: ${{env:{WH_ENV_PREFIXO}SENHA}}."
    for txt in (h["valor"], h["senha"]):
        for nome in WH_ENV_RX.findall(txt or ""):
            if not nome.startswith(WH_ENV_PREFIXO):
                return None, f"Variável {nome} não permitida: use nomes que começam com {WH_ENV_PREFIXO}."
    try:
        wh_http_montar({"http": h}, {"evento": "teste", "titulo": "Teste", "texto": "Teste", "sev": "ok", "campos": {"Equipamento": "rt-01"}, "quando": agora()}, revelar=False)
    except ValueError as ex:
        return None, str(ex)
    return h, None


def webhook_enviar(w, m):
    metodo, cab = "POST", {"Content-Type": "application/json", "User-Agent": "Phantom"}
    if w["formato"] == "http":
        try:
            metodo, cab, txt = wh_http_montar(w, m)
        except ValueError as ex:
            _webhook_estado[w["id"]] = {"quando": agora(), "ok": False, "detalhe": str(ex)[:200]}
            return False, str(ex)[:200]
        dados = txt.encode()
    else:
        dados = json.dumps(webhook_corpo(w["formato"], m), ensure_ascii=False).encode()
    for tentativa in range(4):  # 429 (limite de envio do Discord/Slack/Teams): espera o tempo pedido e tenta de novo
        r = urllib.request.Request(w["url"], data=dados, method=metodo, headers=cab)
        try:
            with saida_abrir(r, 15) as resp:
                ok, det = 200 <= resp.status < 300, f"HTTP {resp.status}"
        except urllib.error.HTTPError as e:
            corpo_ = e.read().decode("utf-8", "replace")
            ok, det = False, f"HTTP {e.code}: {corpo_[:200]}"
            if e.code == 429 and tentativa < 3:
                try:
                    espera = float(json.loads(corpo_).get("retry_after") or 0)
                except (ValueError, AttributeError):
                    espera = 0
                espera = espera or float(e.headers.get("Retry-After") or 1)
                time.sleep(min(10.0, max(0.3, espera)) + 0.1)
                continue
        except (urllib.error.URLError, OSError) as e:
            ok, det = False, f"sem conexão: {getattr(e, 'reason', e)}"
        break
    _webhook_estado[w["id"]] = {"quando": agora(), "ok": ok, "detalhe": det}
    return ok, det


SYSLOG_GRUPO_MAX = 20  # mensagens por ciclo (cada uma é um grupo equipamento + regra); o resto vai num resumo


def _webhook_syslog_alertas():
    """Alertas novos das regras de syslog desde o último ciclo (a cada 30 s), agrupados por equipamento + regra:
    12 "Interface Down" do mesmo roteador viram 1 mensagem com o contador, em vez de 12."""
    if not any("syslog_alerta" in w["eventos"] for w in webhook_lista(True)):
        return
    sc = syslog_db()
    if not sc:
        return
    with closing(sc):
        try:
            ultimo = int(cfg().get("webhook_syslog_cursor") or 0)
            maior = sc.execute("SELECT COALESCE(MAX(id), 0) FROM eventos").fetchone()[0]
            if not ultimo or ultimo > maior:  # primeira vez (ou banco recriado): começa de agora, sem mandar o histórico
                cfg_salvar({"webhook_syslog_cursor": str(maior)})
                return
            rs = [dict(r) for r in sc.execute("SELECT * FROM eventos WHERE id > ? AND id <= ? AND alerta=1 ORDER BY id LIMIT 5000", (ultimo, maior))]
        except sqlite3.Error:
            return
    cfg_salvar({"webhook_syslog_cursor": str(maior)})
    if not rs:
        return
    grupos = {}
    for e in rs:
        g = grupos.setdefault((e["ip"], e["regra_id"] or e["regra"]), [])
        g.append(e)
    ordem = {"critico": 0, "alto": 1, "medio": 2, "baixo": 3}
    lista = sorted(grupos.values(), key=lambda g: (min(ordem.get(x["sev"], 4) for x in g), -len(g)))
    sevn = {"critico": "Crítico", "alto": "Alto", "medio": "Médio", "baixo": "Baixo"}
    for g in lista[:SYSLOG_GRUPO_MAX]:
        e, n = g[-1], len(g)  # o mais recente representa o grupo
        try:
            campos = json.loads(e.get("campos") or "{}")
        except ValueError:
            campos = {}
        objs = []
        for x in g:  # interfaces / vizinhos diferentes dentro do grupo
            try:
                cx = json.loads(x.get("campos") or "{}")
            except ValueError:
                cx = {}
            o = cx.get("interface") or cx.get("vizinho")
            if o and o not in objs:
                objs.append(str(o))
        if len(objs) > 1:
            campos.pop("interface", None)
            campos.pop("vizinho", None)
        sev = min((x["sev"] for x in g), key=lambda v: ordem.get(v, 4))
        quando = e["quando"][11:]
        texto = f"{e['equipamento'] or e['ip']} às {quando}." if n == 1 else f"{e['equipamento'] or e['ip']}: {n} ocorrências entre {g[0]['quando'][11:]} e {quando}."
        webhook_enfileirar("syslog_alerta", f"Syslog: {e['regra']}" + (f" (× {n})" if n > 1 else ""), texto,
                           "erro" if sev in ("critico", "alto") else "aviso" if sev == "medio" else "info",
                           {"Equipamento": e["equipamento"] or "", "IP": e["ip"], "Regra": e["regra"], "Severidade": sevn.get(sev, "Info"),
                            **({"Ocorrências": str(n)} if n > 1 else {}), **({"Objetos": ", ".join(objs[:15]) + (f" +{len(objs) - 15}" if len(objs) > 15 else "")} if len(objs) > 1 else {}),
                            **{str(k): str(v) for k, v in campos.items()}, "Mensagem": (e.get("linha") or "")[:300]})
    if len(lista) > SYSLOG_GRUPO_MAX:  # muitos equipamentos/regras diferentes: resume o resto numa mensagem só
        resto = lista[SYSLOG_GRUPO_MAX:]
        webhook_enfileirar("syslog_alerta", "Syslog: rajada de alertas", f"Mais {sum(len(g) for g in resto)} alerta(s) em {len(resto)} grupo(s) de equipamento e regra. Veja o dashboard do Phantom.", "aviso")


_webhook_coletor = {"parado": False, "disco": 0.0, "aviso_disco": None}


def _webhook_vigia_coletor():
    """Coletor de syslog ligado mas parado/travado, e disco abaixo do mínimo livre configurado."""
    c = cfg()
    if c.get("syslog_rx_ativo") != "1":
        _webhook_coletor["parado"] = False
        return
    e = syslog_estado()
    bat = 0.0
    sc = syslog_db()
    est = {}
    if sc:
        with closing(sc):
            try:
                est = {r["chave"]: r["valor"] for r in sc.execute("SELECT chave, valor FROM estado")}
                bat = float(est.get("batimento") or 0)
            except (sqlite3.Error, ValueError):
                pass
    p = _syslog_proc["p"]
    vivo = p is not None and p.poll() is None
    parado = not vivo or (bat and time.time() - bat > 90)
    if parado and not _webhook_coletor["parado"] and time.time() - _syslog_proc.get("inicio", 0) > 60:
        _webhook_coletor["parado"] = True
        webhook_enfileirar("coletor", "Syslog: coletor parado", "O coletor de syslog do Phantom não está recebendo mensagens.", "erro",
                           {"Porta UDP": str(SYSLOG_PORTA), "Erro": e.get("erro") or ("sem batimento há mais de 90 s" if vivo else "processo parado")})
    elif not parado and _webhook_coletor["parado"]:
        _webhook_coletor["parado"] = False
        webhook_enfileirar("coletor", "Syslog: coletor normalizado", "O coletor de syslog voltou a funcionar.", "ok", {"Porta UDP": str(SYSLOG_PORTA)})
    try:
        livre = shutil.disk_usage(DATA).free / 1024 ** 3
        minimo = max(1, int(c.get("syslog_rx_livre_gb") or 10))
        if livre < minimo and time.time() - _webhook_coletor["disco"] > 6 * 3600:  # no máximo um aviso a cada 6 h
            _webhook_coletor["disco"] = time.time()
            webhook_enfileirar("coletor", "Disco: pouco espaço livre", f"Restam {livre:.1f} GB livres no disco de dados do Phantom (mínimo configurado: {minimo} GB).",
                               "aviso", {"Livre": f"{livre:.1f} GB", "Mínimo": f"{minimo} GB"})
    except OSError:
        pass
    av = est.get("aviso_disco")
    if av and _webhook_coletor["aviso_disco"] is not None and av != _webhook_coletor["aviso_disco"]:
        webhook_enfileirar("coletor", "Syslog: arquivo apagado por falta de espaço", av, "aviso", {})
    _webhook_coletor["aviso_disco"] = av or ""



# ---------------------------------------------------------------------------
# Dashboard de links: histórico de testes, monitoramento, manutenção, SLA
# ---------------------------------------------------------------------------
LINKS_HIST_DIAS = 400
LINKS_GAP_MAX = 3 * 3600      # sem resultado por mais que isso: período não monitorado (SLA)
_links_mon = {"ult": None, "erro": "", "rodando": False, "testados": 0, "falhas": 0, "dur_s": 0}

def links_tabelas():
    with _db_lock, closing(conectar()) as c, c:
        c.execute("CREATE TABLE IF NOT EXISTS circuito_hist(id INTEGER PRIMARY KEY, circuito_id INTEGER NOT NULL, epoch REAL NOT NULL, "
                  "ok INTEGER NOT NULL, ligado INTEGER NOT NULL DEFAULT 1, resumo TEXT, origem TEXT)")
        c.execute("CREATE INDEX IF NOT EXISTS ix_circuito_hist_ep ON circuito_hist(epoch)")
        c.execute("CREATE INDEX IF NOT EXISTS ix_circuito_hist_ce ON circuito_hist(circuito_id, epoch)")
        c.execute("CREATE TABLE IF NOT EXISTS links_manutencao(id INTEGER PRIMARY KEY, grupo_id INTEGER, circuito_id INTEGER, "
                  "inicio REAL NOT NULL, ate REAL NOT NULL, motivo TEXT, por TEXT)")
        cols = [r[1] for r in c.execute("PRAGMA table_info(grupos)")]
        for col, tipo in (("lat", "REAL"), ("lon", "REAL"), ("localidade_id", "INTEGER")):
            if col not in cols:
                c.execute(f"ALTER TABLE grupos ADD COLUMN {col} {tipo}")
        c.execute("CREATE TABLE IF NOT EXISTS localidades(id INTEGER PRIMARY KEY, codigo TEXT NOT NULL UNIQUE COLLATE NOCASE, nome TEXT, "
                  "cidade TEXT, uf TEXT, pais TEXT, lat REAL, lon REAL, criado TEXT)")


def links_manut_ativas(c=None):
    """{'g': {grupo_id: m}, 'c': {circuito_id: m}} das manutenções em vigor."""
    agora_e = time.time()
    def ler(cx):
        return [dict(r) for r in cx.execute("SELECT * FROM links_manutencao WHERE inicio <= ? AND ate > ?", (agora_e, agora_e))]
    if c is not None:
        rs = ler(c)
    else:
        with closing(conectar()) as cx:
            rs = ler(cx)
    out = {"g": {}, "c": {}}
    for m in rs:
        if m["circuito_id"]:
            out["c"][m["circuito_id"]] = m
        elif m["grupo_id"]:
            out["g"][m["grupo_id"]] = m
    return out


def links_em_manutencao(circ, manut):
    return manut["c"].get(circ["id"]) or manut["g"].get(circ.get("grupo_id"))


def links_teste_gravar(circ, res, quem, origem):
    """Grava o resultado no circuito e no histórico; avisa nos webhooks quando o status muda (UP <-> DOWN)."""
    ok = 1 if res["ok"] else 0
    with _db_lock, closing(conectar()) as c, c:
        ant = c.execute("SELECT teste_ok, ligado FROM circuitos WHERE id=?", (circ["id"],)).fetchone()
        c.execute("UPDATE circuitos SET teste_ok=?, teste_quando=?, teste_txt=?, teste_motivo=?, teste_saida=?, teste_por=?, teste_comando=? WHERE id=?",
                  (ok, agora(), res["resumo"], res["motivo"], (res["saida"] or "")[-20000:], quem, res["comando"], circ["id"]))
        ligado = int(ant["ligado"]) if ant else int(circ.get("ligado") or 1)
        c.execute("INSERT INTO circuito_hist(circuito_id, epoch, ok, ligado, resumo, origem) VALUES(?,?,?,?,?,?)",
                  (circ["id"], time.time(), ok, ligado, res["resumo"] or "", origem))
        manut = links_manut_ativas(c)
    antes = None if not ant or ant["teste_ok"] is None else int(ant["teste_ok"])
    if ligado and antes is not None and antes != ok and not links_em_manutencao(circ, manut):
        grupo = circ.get("grupo_nome") or ""
        campos = {"Site": grupo, "Circuito": circ["nome"], "Operadora": " · ".join(x for x in (circ.get("operadora"), circ.get("velocidade")) if x),
                  "Designação": circ.get("designacao") or "", "Equipamento": f"{circ.get('equipamento') or circ.get('host')} {circ.get('interface') or ''}".strip(),
                  "Resultado": res["resumo"] or "", "Origem": "monitoramento" if origem == "monitor" else f"teste manual ({quem})"}
        if ok:
            webhook_enfileirar("link", f"Link Status UP: {circ['nome']}", f"{circ['nome']} ({grupo}) voltou a responder.", "ok", campos)
        else:
            webhook_enfileirar("link", f"Link Status DOWN: {circ['nome']}", f"{circ['nome']} ({grupo}) parou de responder: {res['resumo']}.", "erro",
                               {**campos, **({"Motivo": res["motivo"][:300]} if res.get("motivo") else {})})


def _links_circuitos_monitor():
    with closing(conectar()) as c:
        cs = [circ_dict(r) for r in c.execute("SELECT c.*, g.nome AS grupo_nome FROM circuitos c JOIN grupos g ON g.id=c.grupo_id "
                                              "WHERE COALESCE(c.teste_tipo,'')<>''")]
        manut = links_manut_ativas(c)
    return [x for x in cs if not links_em_manutencao(x, manut)]


_links_rodada_lk = threading.Lock()


def links_monitor_rodada(origem="monitor"):
    """Uma rodada por vez (agendada ou pedida pelo botão Atualizar tudo). Devolve False se já havia uma em andamento."""
    if not _links_rodada_lk.acquire(blocking=False):
        return False
    try:
        _links_monitor_rodada(origem)
        return True
    finally:
        _links_rodada_lk.release()


def _links_monitor_rodada(origem="monitor"):
    """Uma rodada: testa todos os circuitos com teste configurado (fora os em manutenção), N por vez, com a conta de serviço."""
    from concurrent.futures import ThreadPoolExecutor
    _links_mon.update(rodando=True, total=0, feitos=0, testando=[], origem=origem, inicio=agora())
    t0, testados, falhas, sem = time.time(), 0, 0, set()
    n_up = n_down = n_sem = 0
    try:
        alvos = []
        for x in _links_circuitos_monitor():
            u, p, _ = api_credenciais(x["fabricante"])
            if not (u and p):
                sem.add(FABRICANTES.get(x["fabricante"], {}).get("label", x["fabricante"]))
                continue
            if checar_comandos(x["fabricante"], teste_comandos(x)):
                continue
            alvos.append(x)
        _links_mon.update(total=len(alvos))
        quem = "monitoramento" if origem == "monitor" else origem
        def um(x):
            batida("links-monitor", f"rodada em andamento ({x['nome']})")
            with _testes_lk:
                _links_mon["testando"] = _links_mon.get("testando", []) + [x["id"]]
            try:
                r, _ = teste_unico(x, None, quem, "monitor")
            finally:
                with _testes_lk:
                    _links_mon["testando"] = [i for i in _links_mon.get("testando", []) if i != x["id"]]
                    _links_mon["feitos"] = _links_mon.get("feitos", 0) + 1
            return r
        with ThreadPoolExecutor(max_workers=links_monitor_paralelo()) as ex:
            for r in ex.map(um, alvos):
                testados += 1
                if r["ok"]:
                    n_up += 1
                elif (r.get("resumo") or "") == "sem conexão":  # o teste nem conseguiu rodar (equipamento inacessível, SSH)
                    n_sem += 1
                else:
                    n_down += 1
                falhas += 0 if r["ok"] else 1
        _links_mon.update(erro=("Sem conta de serviço no .env para: " + ", ".join(sorted(sem)) + ".") if sem else "")
    except Exception as ex:  # noqa: BLE001
        _links_mon.update(erro=str(ex)[:300])
    finally:
        _links_mon.update(rodando=False, ult=agora(), testados=testados, falhas=falhas, up=n_up, down=n_down, sem_conexao=n_sem, dur_s=round(time.time() - t0, 1), paralelo=links_monitor_paralelo(), testando=[])
        batida("links-monitor", f"última rodada: {testados} testado(s) em {round(time.time() - t0, 1)} s")


LINKS_MON_MIN_SEG, LINKS_MON_MAX_SEG = 30, 24 * 3600
LINKS_PARALELO_MAX = 16


def links_monitor_paralelo(c=None):
    """Quantos testes do monitoramento rodam ao mesmo tempo (padrão 4)."""
    try:
        return max(1, min(LINKS_PARALELO_MAX, int((c or cfg()).get("links_monitor_paralelo") or 4)))
    except (TypeError, ValueError):
        return 4


def links_monitor_seg(c=None):
    """Intervalo do monitoramento em segundos (0 = desligado). Lê o valor novo em segundos; senão o antigo em minutos."""
    c = c or cfg()
    try:
        if str(c.get("links_monitor_seg") or "").strip() != "":
            return max(0, int(c["links_monitor_seg"]))
        return max(0, int(c.get("links_monitor_min") or 0)) * 60
    except ValueError:
        return 0


def trabalhador_links():
    prox, limpeza, ultimo_seg = 0, 0, None
    while True:
        batida("links-monitor")
        try:
            seg = links_monitor_seg()
            if seg != ultimo_seg:  # intervalo mudou: recalcula a próxima rodada a partir da última
                ultimo_seg = seg
                prox = 0
            if seg > 0 and time.time() >= prox and not _links_mon["rodando"]:
                prox = time.time() + seg
                links_monitor_rodada()
            elif seg <= 0:
                prox = 0
            if time.time() >= limpeza:
                limpeza = time.time() + 86400
                with _db_lock, closing(conectar()) as c, c:
                    c.execute("DELETE FROM circuito_hist WHERE epoch < ?", (time.time() - LINKS_HIST_DIAS * 86400,))
                    c.execute("DELETE FROM links_manutencao WHERE ate < ?", (time.time() - 30 * 86400,))
        except Exception as ex:  # noqa: BLE001
            print("monitoramento de links:", ex, flush=True)
        time.sleep(5)


def _links_intervalos(c, de_e, ate_e, ids=None):
    """Interrupções (circuito ligado, teste DOWN) que tocam a janela: [(circuito_id, inicio, fim, em_andamento)]."""
    agora_e = time.time()
    filtro = f" AND circuito_id IN ({','.join(str(int(i)) for i in ids)})" if ids else ""
    ant = {r["circuito_id"]: r for r in c.execute(  # último resultado antes da janela
        "SELECT h.* FROM circuito_hist h JOIN (SELECT circuito_id, MAX(epoch) AS e FROM circuito_hist WHERE epoch < ?" + filtro +
        " GROUP BY circuito_id) u ON u.circuito_id=h.circuito_id AND u.e=h.epoch", (de_e,))}
    por = {}
    for r in c.execute("SELECT circuito_id, epoch, ok, ligado FROM circuito_hist WHERE epoch >= ? AND epoch <= ?" + filtro + " ORDER BY epoch", (de_e, ate_e)):
        por.setdefault(r["circuito_id"], []).append(r)
    out = []
    for cid in set(ant) | set(por):
        ini = None
        a = ant.get(cid)
        if a and not a["ok"] and a["ligado"] and de_e - a["epoch"] < LINKS_GAP_MAX:
            ini = a["epoch"]
        ult = a["epoch"] if a else None
        for r in por.get(cid, []):
            if ini is not None and ult is not None and r["epoch"] - ult > LINKS_GAP_MAX:  # buraco grande: fecha no último visto
                out.append((cid, ini, ult, False)); ini = None
            if not r["ok"] and r["ligado"]:
                ini = r["epoch"] if ini is None else ini
            elif ini is not None:
                out.append((cid, ini, r["epoch"], False)); ini = None
            ult = r["epoch"]
        if ini is not None:
            fim = min(ate_e, agora_e) if ult and agora_e - ult < LINKS_GAP_MAX else ult
            out.append((cid, ini, fim, fim >= min(ate_e, agora_e) - 1))
    return out


def _links_janela(q):
    def ler(v):
        if not v:
            return None
        try:
            return float(v)
        except ValueError:
            return datetime.strptime(v.strip()[:16], "%Y-%m-%d %H:%M").replace(tzinfo=FUSO).timestamp()
    ate_e = ler(q.get("ate")) or time.time()
    de_e = ler(q.get("de")) or ate_e - float(q.get("horas") or 24) * 3600
    if ate_e - de_e > 31 * 86400:
        de_e = ate_e - 31 * 86400
    return de_e, ate_e


def _fmt_e(e):
    return datetime.fromtimestamp(e, FUSO).strftime("%Y-%m-%d %H:%M:%S") if e else ""


async def links_dash(req):
    """Dados extras do Dashboard: manutenção, desde quando está DOWN, últimas 24 h por hora, eventos de syslog, monitoramento, coordenadas."""
    def calc():
        agora_e = time.time()
        with closing(conectar()) as c:
            manut = links_manut_ativas(c)
            ini24 = agora_e - 24 * 3600
            h24 = {}
            for r in c.execute("SELECT circuito_id, CAST((epoch - ?) / 3600 AS INTEGER) AS h, MIN(ok) AS ok FROM circuito_hist "
                               "WHERE epoch >= ? GROUP BY circuito_id, h", (ini24, ini24)):
                h24.setdefault(r["circuito_id"], [None] * 24)
                if 0 <= r["h"] < 24:
                    h24[r["circuito_id"]][r["h"]] = "ok" if r["ok"] else "fa"
            desde = {}
            for (cid,) in c.execute("SELECT id FROM circuitos WHERE teste_ok=0 AND ligado=1").fetchall():
                ok_e = c.execute("SELECT MAX(epoch) FROM circuito_hist WHERE circuito_id=? AND (ok=1 OR ligado=0)", (cid,)).fetchone()[0] or 0
                ini = c.execute("SELECT MIN(epoch) FROM circuito_hist WHERE circuito_id=? AND ok=0 AND epoch > ?", (cid, ok_e)).fetchone()[0]
                if ini:
                    desde[cid] = _fmt_e(ini)
            locs = {r["id"]: dict(r) for r in c.execute("SELECT * FROM localidades")}
            gl = {r["id"]: r["localidade_id"] for r in c.execute("SELECT id, localidade_id FROM grupos")}
            csite = {r["id"]: (r["site"] or "").strip().upper() for r in c.execute("SELECT id, site FROM circuitos WHERE TRIM(COALESCE(site,''))<>''")}
        coords, loc, ccoords, cloc = {}, {}, {}, {}
        por_cod = {lo["codigo"].upper(): lo for lo in locs.values()}
        for cid, cod in csite.items():  # o Site do circuito (ex.: SP3) aponta para a localidade de mesmo código
            lo = por_cod.get(cod)
            if lo:
                cloc[cid] = {k: lo[k] for k in ("codigo", "nome", "cidade", "uf", "pais")}
                if lo["lat"] is not None and lo["lon"] is not None:
                    ccoords[cid] = [lo["lat"], lo["lon"]]
        for gid, lid in gl.items():
            lo = locs.get(lid)
            if lo:
                loc[gid] = {k: lo[k] for k in ("codigo", "nome", "cidade", "uf", "pais")}
                if lo["lat"] is not None and lo["lon"] is not None:
                    coords[gid] = [lo["lat"], lo["lon"]]
        sx = {}
        sc = syslog_db()
        if sc:
            circs = _syslog_circuitos()
            ini_s = (agora_sp() - timedelta(hours=6)).strftime("%Y-%m-%d %H:%M:%S")
            with closing(sc):
                try:
                    rows = list(sc.execute("SELECT * FROM eventos WHERE quando >= ? AND (sev IN ('critico','alto') OR alerta=1) ORDER BY id DESC LIMIT 3000", (ini_s,)))
                except sqlite3.Error:
                    rows = []
            for r in rows:
                e = dict(r)
                try:
                    e["campos"] = json.loads(e["campos"] or "{}")
                except ValueError:
                    e["campos"] = {}
                ci = syslog_impacto(e, circs)
                if ci and len(sx.setdefault(ci["id"], [])) < 3:
                    sx[ci["id"]].append({"quando": e["quando"], "regra": e["regra"], "sev": e["sev"], "equipamento": e.get("equipamento") or e["ip"],
                                         "ip": e["ip"], "mensagem": (e.get("linha") or "")[:240]})
        return {"ok": True, "manut": {"g": manut["g"], "c": manut["c"]}, "desde": desde, "h24": h24, "syslog": sx, "coords": coords, "loc": loc, "ccoords": ccoords, "cloc": cloc,
                "modelo": cfg().get("links_chamado_modelo") or LINKS_MODELO_PADRAO,
                "monitor": {"seg": links_monitor_seg(), **_links_mon, "paralelo": links_monitor_paralelo()}, "agora": _fmt_e(agora_e)}
    return j(await run_in_threadpool(calc))


def _links_passo(span_s):
    h = span_s / 3600
    return 5 if h <= 6 else 15 if h <= 24 else 60 if h <= 24 * 7 else 360


async def links_linha(req):
    """Linha do tempo das interrupções: por barra, quantos circuitos estavam DOWN; e a lista das interrupções na janela."""
    try:
        de_e, ate_e = _links_janela(req.query_params)
    except ValueError:
        return erro("Período inválido.")
    def calc():
        passo = _links_passo(ate_e - de_e) * 60
        b0 = de_e - (de_e % passo)
        nb = int((ate_e - b0) // passo) + 1
        with closing(conectar()) as c:
            iv = _links_intervalos(c, de_e, ate_e)
            info = {r["id"]: dict(r) for r in c.execute("SELECT c.id, c.nome, c.operadora, c.designacao, g.nome AS grupo FROM circuitos c JOIN grupos g ON g.id=c.grupo_id")}
        cont = [set() for _ in range(nb)]
        for cid, ini, fim, _a in iv:
            i0 = max(0, int((max(ini, de_e) - b0) // passo)); i1 = min(nb - 1, int((min(fim, ate_e) - b0) // passo))
            for i in range(i0, i1 + 1):
                cont[i].add(cid)
        serie = [[_fmt_e(b0 + i * passo)[:16], len(cont[i]), sorted(cont[i])] for i in range(nb)]  # 3º item: circuitos DOWN na barra
        usados = set().union(*cont) if cont else set()
        nomes = {cid: {"circuito": info[cid]["nome"], "site": info[cid]["grupo"]} for cid in usados if cid in info}
        lst = sorted(({"circuito_id": cid, "circuito": info.get(cid, {}).get("nome", f"#{cid}"), "site": info.get(cid, {}).get("grupo", ""),
                       "operadora": info.get(cid, {}).get("operadora", ""), "inicio": _fmt_e(ini), "fim": "" if a else _fmt_e(fim),
                       "dur_s": int(fim - ini), "andamento": a} for cid, ini, fim, a in iv if cid in info), key=lambda x: x["inicio"], reverse=True)
        return {"ok": True, "passo": passo // 60, "serie": serie, "interrupcoes": lst[:300], "total": len(lst),
                "de": _fmt_e(de_e)[:16], "ate": _fmt_e(ate_e)[:16], "nomes": nomes}
    return j(await run_in_threadpool(calc))


def _links_sla(de_e, ate_e):
    with closing(conectar()) as c:
        circs = [dict(r) for r in c.execute("SELECT c.id, c.grupo_id, c.nome, c.operadora, c.designacao, c.tipo, g.nome AS grupo FROM circuitos c JOIN grupos g ON g.id=c.grupo_id")]
        rows = {}
        ant = {r["circuito_id"]: r for r in c.execute(
            "SELECT h.* FROM circuito_hist h JOIN (SELECT circuito_id, MAX(epoch) AS e FROM circuito_hist WHERE epoch < ? GROUP BY circuito_id) u "
            "ON u.circuito_id=h.circuito_id AND u.e=h.epoch", (de_e,))}
        for r in c.execute("SELECT circuito_id, epoch, ok, ligado FROM circuito_hist WHERE epoch >= ? AND epoch <= ? ORDER BY epoch", (de_e, ate_e)):
            rows.setdefault(r["circuito_id"], []).append(r)
        mts = [dict(r) for r in c.execute("SELECT * FROM links_manutencao WHERE ate > ? AND inicio < ?", (de_e, ate_e))]
    fim_e = min(ate_e, time.time())
    out = []
    for x in circs:
        pts = ([(de_e, ant[x["id"]]["ok"], ant[x["id"]]["ligado"])] if x["id"] in ant and de_e - ant[x["id"]]["epoch"] < LINKS_GAP_MAX else []) + \
              [(r["epoch"], r["ok"], r["ligado"]) for r in rows.get(x["id"], [])]
        if not pts:
            continue
        mon = down = 0.0; quedas = 0; prev_ok = None
        mx = [(m["inicio"], m["ate"]) for m in mts if m["circuito_id"] == x["id"] or (m["grupo_id"] and not m["circuito_id"] and m["grupo_id"] == x.get("grupo_id"))]
        for i, (e, ok, lig) in enumerate(pts):
            nxt = pts[i + 1][0] if i + 1 < len(pts) else fim_e
            dur = min(nxt - e, LINKS_GAP_MAX)
            if dur <= 0 or not lig:
                prev_ok = ok; continue
            em_m = sum(max(0, min(e + dur, b) - max(e, a)) for a, b in mx)
            mon += dur - em_m
            if not ok:
                down += dur - em_m
                if prev_ok != 0:
                    quedas += 1
            prev_ok = ok
        if mon <= 0:
            continue
        out.append({**x, "monitorado_s": int(mon), "down_s": int(down), "disp": round((1 - down / mon) * 100, 3), "quedas": quedas})
    ops = {}
    for r in out:
        o = ops.setdefault(r["operadora"] or "(sem operadora)", {"operadora": r["operadora"] or "(sem operadora)", "monitorado_s": 0, "down_s": 0, "circuitos": 0, "quedas": 0})
        o["monitorado_s"] += r["monitorado_s"]; o["down_s"] += r["down_s"]; o["circuitos"] += 1; o["quedas"] += r["quedas"]
    for o in ops.values():
        o["disp"] = round((1 - o["down_s"] / o["monitorado_s"]) * 100, 3) if o["monitorado_s"] else None
    return sorted(out, key=lambda r: r["disp"]), sorted(ops.values(), key=lambda o: o["disp"] if o["disp"] is not None else 101)


def _csv_resp(nome, cab, linhas):
    import csv, io
    b = io.StringIO()
    w = csv.writer(b, delimiter=";")
    w.writerow(cab)
    w.writerows(linhas)
    return Response("\ufeff" + b.getvalue(), media_type="text/csv; charset=utf-8",
                    headers={"Content-Disposition": f'attachment; filename="{nome}"', "Cache-Control": "no-store"})


def _dur_txt(s):
    s = int(s or 0)
    d, s = divmod(s, 86400); h, s = divmod(s, 3600); m = s // 60
    return (f"{d}d " if d else "") + (f"{h}h " if h or d else "") + f"{m}min"


async def links_sla(req):
    q = req.query_params
    mes = (q.get("mes") or agora_sp().strftime("%Y-%m")).strip()
    try:
        ini = datetime.strptime(mes + "-01", "%Y-%m-%d").replace(tzinfo=FUSO)
    except ValueError:
        return erro("Mês inválido.")
    fim = (ini.replace(day=28) + timedelta(days=4)).replace(day=1)
    circs, ops = await run_in_threadpool(_links_sla, ini.timestamp(), fim.timestamp())
    if q.get("formato") == "csv":
        return _csv_resp(f"phantom-sla-{mes}.csv", ["Site", "Circuito", "Operadora", "Designação", "Tipo", "Disponibilidade (%)", "Tempo DOWN", "Interrupções", "Tempo monitorado"],
                         [[r["grupo"], r["nome"], r["operadora"], r["designacao"], r["tipo"], f"{r['disp']:.3f}".replace(".", ","), _dur_txt(r["down_s"]), r["quedas"], _dur_txt(r["monitorado_s"])] for r in circs])
    return j({"ok": True, "mes": mes, "circuitos": circs, "operadoras": ops})


async def links_exportar_status(req):
    def calc():
        with closing(conectar()) as c:
            rs = [circ_dict(r) for r in c.execute("SELECT c.*, g.nome AS grupo_nome, g.site AS grupo_site FROM circuitos c JOIN grupos g ON g.id=c.grupo_id ORDER BY g.ordem, g.id, c.id")]
            manut = links_manut_ativas(c)
            desde = {cid: _fmt_e(ini) for cid, ini, fim, a in _links_intervalos(c, time.time() - 31 * 86400, time.time()) if a}
        linhas = []
        for x in rs:
            st = "Em manutenção" if links_em_manutencao(x, manut) else "Sem teste" if not x.get("teste_tipo") else "Não testado" if x.get("teste_ok") is None else \
                ("UP" if x["teste_ok"] else "DOWN") + ("" if x["ligado"] else " (desligado no Phantom)")
            linhas.append([x["grupo_nome"], x.get("grupo_site") or "", x["nome"], x.get("operadora") or "", x.get("designacao") or "", x.get("tipo") or "",
                           x.get("velocidade") or "", f"{x.get('equipamento') or x['host']} {x.get('interface') or ''}".strip(), st,
                           x.get("teste_txt") or "", x.get("teste_quando") or "", desde.get(x["id"], "")])
        return linhas
    linhas = await run_in_threadpool(calc)
    return _csv_resp(f"phantom-links-{agora_sp().strftime('%Y%m%d-%H%M')}.csv",
                     ["Site", "Código do site", "Circuito", "Operadora", "Designação", "Tipo", "Velocidade", "Equipamento", "Status", "Resultado do teste", "Último teste", "DOWN desde"], linhas)


async def links_manutencao_api(req):
    if req.method == "GET":
        with closing(conectar()) as c:
            return j({"ok": True, "itens": [dict(r) for r in c.execute("SELECT * FROM links_manutencao WHERE ate > ? ORDER BY ate", (time.time(),))]})
    if (m := exigir_operador(req)):
        return erro(m, 403)
    d = await corpo(req)
    gid, cid = d.get("grupo_id"), d.get("circuito_id")
    try:
        horas = float(d.get("horas") or 0)
    except (TypeError, ValueError):
        return erro("Duração inválida.")
    if not (0 < horas <= 24 * 30):
        return erro("Informe a duração (até 30 dias).")
    motivo = str(d.get("motivo") or "").strip()[:200]
    with _db_lock, closing(conectar()) as c, c:
        if cid:
            r = c.execute("SELECT c.id, c.nome, g.nome AS grupo FROM circuitos c JOIN grupos g ON g.id=c.grupo_id WHERE c.id=?", (int(cid),)).fetchone()
            if not r:
                return erro("Circuito não encontrado.", 404)
            c.execute("DELETE FROM links_manutencao WHERE circuito_id=? AND ate > ?", (r["id"], time.time()))
            alvo = f"{r['nome']} ({r['grupo']})"
            c.execute("INSERT INTO links_manutencao(grupo_id, circuito_id, inicio, ate, motivo, por) VALUES(NULL,?,?,?,?,?)",
                      (r["id"], time.time(), time.time() + horas * 3600, motivo, req.state.usuario["usuario"]))
        elif gid:
            r = c.execute("SELECT id, nome FROM grupos WHERE id=?", (int(gid),)).fetchone()
            if not r:
                return erro("Site não encontrado.", 404)
            c.execute("DELETE FROM links_manutencao WHERE grupo_id=? AND circuito_id IS NULL AND ate > ?", (r["id"], time.time()))
            alvo = f"site {r['nome']}"
            c.execute("INSERT INTO links_manutencao(grupo_id, circuito_id, inicio, ate, motivo, por) VALUES(?,NULL,?,?,?,?)",
                      (r["id"], time.time(), time.time() + horas * 3600, motivo, req.state.usuario["usuario"]))
        else:
            return erro("Informe o circuito ou o site.")
    auditar(req, "circuitos", "abriu janela de manutenção", alvo, {"horas": horas, "motivo": motivo})
    return j({"ok": True})


async def links_manutencao_del(req):
    if (m := exigir_operador(req)):
        return erro(m, 403)
    with _db_lock, closing(conectar()) as c, c:
        r = c.execute("SELECT * FROM links_manutencao WHERE id=?", (req.path_params["id"],)).fetchone()
        if not r:
            return erro("Manutenção não encontrada.", 404)
        c.execute("UPDATE links_manutencao SET ate=? WHERE id=?", (time.time(), r["id"]))
    auditar(req, "circuitos", "encerrou janela de manutenção", f"#{r['id']}", {"motivo": r["motivo"]})
    return j({"ok": True})


async def links_rodada_api(req):
    """Atualizar tudo: pede uma rodada imediata no servidor (uma só, compartilhada por quem clicar). Circuitos sem conta
    de serviço no .env voltam em 'fora' para o navegador testar com a credencial de rede do analista."""
    if (m := exigir_operador(req)):
        return erro(m, 403)
    cs = await run_in_threadpool(_links_circuitos_monitor)
    fora = [x["id"] for x in cs if not all(api_credenciais(x["fabricante"])[:2])]
    if len(fora) == len(cs):
        return j({"ok": True, "sem_conta": True, "fora": fora})
    if _links_mon.get("rodando"):
        return j({"ok": True, "ja_rodando": True, "fora": fora, **_links_mon})
    quem = req.state.usuario["usuario"]
    threading.Thread(target=links_monitor_rodada, args=(quem,), daemon=True, name="links-rodada-manual").start()
    auditar(req, "circuitos", "atualizou todos os links", f"{len(cs) - len(fora)} circuito(s)", {})
    return j({"ok": True, "iniciada": True, "fora": fora})


async def links_monitor_api(req):
    if req.method == "GET":
        return j({"ok": True, "seg": links_monitor_seg(), **_links_mon, "paralelo": links_monitor_paralelo()})
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    try:
        seg = int(d["seg"]) if "seg" in d else int(d.get("min") or 0) * 60
    except (TypeError, ValueError):
        return erro("Intervalo inválido.")
    if seg and not (LINKS_MON_MIN_SEG <= seg <= LINKS_MON_MAX_SEG):
        return erro(f"Informe um intervalo entre {LINKS_MON_MIN_SEG} segundos e 24 horas.")
    novo = {"links_monitor_seg": str(seg), "links_monitor_min": str(seg // 60)}
    if "paralelo" in d:
        try:
            par = int(d["paralelo"])
        except (TypeError, ValueError):
            par = 0
        if not 1 <= par <= LINKS_PARALELO_MAX:
            return erro(f"Testes simultâneos: informe um valor entre 1 e {LINKS_PARALELO_MAX}.")
        novo["links_monitor_paralelo"] = str(par)
    cfg_salvar(novo)
    auditar(req, "circuitos", "alterou o monitoramento de links", "desligado" if not seg else f"a cada {seg} s, {links_monitor_paralelo()} simultâneo(s)")
    return j({"ok": True, "seg": seg, "paralelo": links_monitor_paralelo()})


LINKS_MODELO_PADRAO = "Abertura de chamado: circuito indisponível\n\nSite: {site}\nLocalidade: {localidade}\nCircuito: {circuito}\nOperadora: {operadora}\nDesignação: {designacao}\nVelocidade: {velocidade}\nTipo: {tipo}\nEquipamento / interface: {equipamento} {interface}\nIndisponível desde: {desde}\nÚltimo teste: {ultimo_teste} · {resultado}\nDetalhe: {motivo}\n\nSolicitamos verificação e previsão de normalização."
LINKS_MODELO_CAMPOS = ["site", "site_codigo", "localidade", "cidade", "uf", "pais", "circuito", "operadora", "designacao", "velocidade", "tipo",
                       "equipamento", "interface", "desde", "duracao", "ultimo_teste", "resultado", "motivo", "papel", "usuario", "agora"]


def _loc_validar(d):
    cod = str(d.get("codigo") or "").strip()
    if not cod or len(cod) > 40:
        return None, "Informe o código da localidade (até 40 caracteres)."
    out = {"codigo": cod, "nome": str(d.get("nome") or "").strip()[:120], "cidade": str(d.get("cidade") or "").strip()[:120],
           "uf": str(d.get("uf") or "").strip()[:20], "pais": str(d.get("pais") or "").strip()[:60]}
    try:
        lat = None if d.get("lat") in (None, "") else float(str(d["lat"]).replace(",", "."))
        lon = None if d.get("lon") in (None, "") else float(str(d["lon"]).replace(",", "."))
    except ValueError:
        return None, "Latitude/longitude inválidas."
    if (lat is None) != (lon is None) or (lat is not None and not (-90 <= lat <= 90 and -180 <= lon <= 180)):
        return None, "Latitude/longitude inválidas."
    out.update(lat=lat, lon=lon)
    return out, None


async def objetos_localidades(req):
    if req.method == "GET":
        with closing(conectar()) as c:
            uso = {r["localidade_id"]: r["n"] for r in c.execute("SELECT localidade_id, COUNT(*) AS n FROM grupos WHERE localidade_id IS NOT NULL GROUP BY localidade_id")}
            itens = [{**dict(r), "uso": uso.get(r["id"], 0)} for r in c.execute("SELECT * FROM localidades ORDER BY codigo COLLATE NOCASE")]
        return j({"ok": True, "itens": itens})
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    v, m = _loc_validar(d)
    if m:
        return erro(m)
    lid = d.get("id")
    try:
        with _db_lock, closing(conectar()) as c, c:
            if lid:
                if not c.execute("UPDATE localidades SET codigo=?, nome=?, cidade=?, uf=?, pais=?, lat=?, lon=? WHERE id=?",
                                 (v["codigo"], v["nome"], v["cidade"], v["uf"], v["pais"], v["lat"], v["lon"], int(lid))).rowcount:
                    return erro("Localidade não encontrada.", 404)
            else:
                lid = c.execute("INSERT INTO localidades(codigo, nome, cidade, uf, pais, lat, lon, criado) VALUES(?,?,?,?,?,?,?,?)",
                                (v["codigo"], v["nome"], v["cidade"], v["uf"], v["pais"], v["lat"], v["lon"], agora())).lastrowid
            c.execute("INSERT OR IGNORE INTO sites(nome) VALUES(?)", (v["codigo"],))  # o código também vira opção do campo Site do circuito
    except sqlite3.IntegrityError:
        return erro(f"Já existe uma localidade com o código {v['codigo']}.")
    auditar(req, "circuitos", "alterou localidade" if d.get("id") else "criou localidade", v["codigo"], v)
    return j({"ok": True, "id": lid})


async def objetos_localidade_del(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    with _db_lock, closing(conectar()) as c, c:
        r = c.execute("SELECT * FROM localidades WHERE id=?", (req.path_params["id"],)).fetchone()
        if not r:
            return erro("Localidade não encontrada.", 404)
        n = c.execute("SELECT COUNT(*) FROM grupos WHERE localidade_id=?", (r["id"],)).fetchone()[0]
        if n:
            return erro(f"Localidade em uso por {n} grupo(s). Troque a localidade desses grupos primeiro.")
        c.execute("DELETE FROM localidades WHERE id=?", (r["id"],))
    auditar(req, "circuitos", "removeu localidade", r["codigo"])
    return j({"ok": True})


async def objetos_modelo(req):
    if req.method == "GET":
        atual = cfg().get("links_chamado_modelo") or ""
        return j({"ok": True, "modelo": atual or LINKS_MODELO_PADRAO, "padrao": LINKS_MODELO_PADRAO, "personalizado": bool(atual), "campos": LINKS_MODELO_CAMPOS})
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    txt = str(d.get("modelo") or "").replace("\r\n", "\n")
    if len(txt) > 4000:
        return erro("Modelo muito grande (até 4000 caracteres).")
    if d.get("restaurar") or txt.strip() == LINKS_MODELO_PADRAO.strip():
        txt = ""
    cfg_salvar({"links_chamado_modelo": txt})
    auditar(req, "circuitos", "alterou o modelo de texto para chamado", "padrão" if not txt else f"{len(txt)} caracteres")
    return j({"ok": True})


# Caixa de saída no modelo do Zabbix: cada evento é gravado no banco e o entregador do destino faz poucas tentativas
# (padrão 3, a cada 10 s). Esgotou: fica como "Falhou" no Histórico e nunca é reenviado sozinho, então não existe fila
# represada nem rajada de mensagens velhas. Se um evento falha em todas as tentativas, o destino fica "Fora": os eventos
# seguintes não são tentados um a um (viram "Não enviado"); uma vez por minuto o mais recente é usado como sondagem.
# Quando o destino volta, recebe uma única mensagem com os problemas que continuam ativos (opcional por destino).
WH_SONDA_SEG = 60
WH_INSTAVEL_SEG = 600  # falha nos últimos 10 min = Instável
_wh_entregadores, _wh_entregadores_lk = {}, threading.Lock()
_wh_dest = {}  # webhook_id -> {"estado": ok/instavel/fora, "desde", "ultima_falha", "ultimo_ok", "sonda", "erro"}


def wh_entrega_cfg(e):
    e = e or {}
    try:
        tent = max(1, min(10, int(e.get("tentativas", 3))))
        intv = max(1, min(3600, int(e.get("intervalo", 10))))
    except (TypeError, ValueError):
        tent, intv = 3, 10
    return {"tentativas": tent, "intervalo": intv, "aviso_ativos": bool(e.get("aviso_ativos", True))}


def wh_dest_estado(wid):
    d = _wh_dest.setdefault(wid, {"estado": "ok", "desde": None, "ultima_falha": 0, "ultimo_ok": 0, "sonda": 0, "erro": ""})
    if d["estado"] == "instavel" and time.time() - d["ultima_falha"] > WH_INSTAVEL_SEG:
        d["estado"] = "ok"
    return d


def wh_saida_gravar(m):
    """Grava o evento uma vez para cada destino ativo que assina o evento. Devolve os ids dos destinos."""
    ws = [w for w in webhook_lista(True) if m["evento"] in w["eventos"]]
    if not ws:
        return []
    agora_e = time.time()
    with _db_lock, closing(conectar()) as c, c:
        for w in ws:
            c.execute("INSERT INTO webhook_saida(webhook_id, evento, titulo, msg, criado, criado_e, status, proxima) VALUES(?,?,?,?,?,?,'pendente',?)",
                      (w["id"], m["evento"], m["titulo"][:300], json.dumps(m, ensure_ascii=False), m.get("quando") or agora(), agora_e, agora_e))
    return [w["id"] for w in ws]


def wh_garantir_entregador(wid):
    with _wh_entregadores_lk:
        t = _wh_entregadores.get(wid)
        if t and t.is_alive():
            return
        t = threading.Thread(target=_wh_entregador, args=(wid,), daemon=True, name=f"entrega-{wid}")
        _wh_entregadores[wid] = t
        t.start()


def _wh_falha_definitiva(det):
    """Erro que não adianta repetir: 4xx (menos 408/429) ou configuração inválida do destino."""
    if det.startswith("HTTP 408") or det.startswith("HTTP 429"):
        return False
    return det.startswith("HTTP 4") or not (det.startswith("HTTP") or det.startswith("sem conexão"))


def _wh_marcar(ids, status, detalhe, tentativas=None):
    if not ids:
        return
    with _db_lock, closing(conectar()) as c, c:
        for i in ids:
            if tentativas is None:
                c.execute("UPDATE webhook_saida SET status=?, detalhe=?, ultimo=?, proxima=0 WHERE id=?", (status, detalhe[:300], agora(), i))
            else:
                c.execute("UPDATE webhook_saida SET status=?, detalhe=?, ultimo=?, proxima=0, tentativas=? WHERE id=?", (status, detalhe[:300], agora(), tentativas, i))


def _wh_tentar(w, m, tentativas, intervalo):
    """Até N tentativas com intervalo fixo. Devolve (ok, detalhe, tentativas_feitas, definitiva)."""
    det, n = "", 0
    for n in range(1, tentativas + 1):
        ok, det = webhook_enviar(w, m)
        if ok:
            return True, det, n, False
        if _wh_falha_definitiva(det):
            return False, det, n, True
        if n < tentativas:
            time.sleep(intervalo)
    return False, det, n, False


def _links_down_desde(c, cid):
    r = c.execute("SELECT MIN(epoch) FROM circuito_hist WHERE circuito_id=? AND ok=0 AND epoch > "
                  "COALESCE((SELECT MAX(epoch) FROM circuito_hist WHERE circuito_id=? AND ok=1), 0)", (cid, cid)).fetchone()
    return r[0] if r and r[0] else None


def wh_problemas_ativos(w):
    """Problemas que continuam ativos agora, só dos tipos que o destino assina (Link Status e coletor de syslog)."""
    out = []
    if "link" in w["eventos"]:
        agora_e = time.time()
        with closing(conectar()) as c:
            manut = {r[0] for r in c.execute("SELECT circuito_id FROM links_manutencao WHERE circuito_id IS NOT NULL AND inicio <= ? AND ate > ?", (agora_e, agora_e))}
            gman = {r[0] for r in c.execute("SELECT grupo_id FROM links_manutencao WHERE grupo_id IS NOT NULL AND inicio <= ? AND ate > ?", (agora_e, agora_e))}
            for r in c.execute("SELECT c.*, g.nome AS grupo_nome FROM circuitos c JOIN grupos g ON g.id = c.grupo_id WHERE c.teste_ok = 0 AND c.ligado = 1"):
                if r["id"] in manut or r["grupo_id"] in gman:
                    continue
                desde = _links_down_desde(c, r["id"])
                out.append({"tipo": "link", "titulo": f"Link Status DOWN: {r['nome']}", "circuito": r["nome"], "site": r["grupo_nome"],
                            "operadora": r["operadora"] or "", "resultado": r["teste_txt"] or "", "desde_e": desde,
                            "desde": datetime.fromtimestamp(desde, FUSO).strftime("%Y-%m-%d %H:%M:%S") if desde else (r["teste_quando"] or "")})
    if "coletor" in w["eventos"] and _webhook_coletor.get("parado"):
        out.append({"tipo": "coletor", "titulo": "Syslog: coletor parado", "desde": "", "desde_e": None})
    return out


def wh_aviso_ativos(w, fora_desde, registrar_falha=True):
    """Quando o destino volta: uma mensagem só com os problemas ativos (APIs recebem um evento por problema, com o horário real).
    Devolve None (nada a avisar), True (entregue) ou False (destino ainda fora)."""
    if not w["entrega"]["aviso_ativos"]:
        return None
    probs = wh_problemas_ativos(w)
    if not probs:
        return None
    dur = _dur_txt(time.time() - fora_desde) if fora_desde else ""
    msgs = []
    if w["formato"] in ("http", "json"):
        for p in probs:
            if p["tipo"] == "link":
                msgs.append({"evento": "link", "titulo": p["titulo"], "texto": f"{p['circuito']} ({p['site']}) continua sem responder: {p['resultado']}.", "sev": "erro",
                             "campos": {"Site": p["site"], "Circuito": p["circuito"], "Operadora": p["operadora"], "Resultado": p["resultado"], "DOWN desde": p["desde"],
                                        "Origem": "aviso de problemas ativos"}, "quando": p["desde"] or agora()})
            else:
                msgs.append({"evento": "coletor", "titulo": p["titulo"], "texto": "O coletor de syslog do Phantom continua parado.", "sev": "erro", "campos": {}, "quando": agora()})
    else:
        linhas = [f"{p['circuito']} ({p['site']}): DOWN desde {p['desde'][8:10]}/{p['desde'][5:7]} {p['desde'][11:16]}" if p["tipo"] == "link" else "Coletor de syslog parado"
                  for p in probs]
        msgs.append({"evento": "ativos", "titulo": "Envio retomado: problemas ativos",
                     "texto": (f"O destino ficou indisponível por {dur}. " if dur else "") + f"{len(probs)} problema(s) continuam ativos agora. "
                              "O que aconteceu enquanto o destino estava fora está no Histórico de envios do Phantom.",
                     "sev": "aviso", "campos": {"Problemas ativos": "\n".join(linhas[:20]) + (f"\n+{len(linhas) - 20}" if len(linhas) > 20 else "")}, "quando": agora()})
    tudo_ok = True
    for m in msgs:
        ok, det = webhook_enviar(w, m)
        tudo_ok = tudo_ok and ok
        if not ok and not registrar_falha:
            return False
        with _db_lock, closing(conectar()) as c, c:
            c.execute("INSERT INTO webhook_saida(webhook_id, evento, titulo, msg, criado, criado_e, status, tentativas, ultimo, detalhe) VALUES(?,?,?,?,?,?,?,?,?,?)",
                      (w["id"], m["evento"], m["titulo"][:300], json.dumps(m, ensure_ascii=False), agora(), time.time(), "enviado" if ok else "falhou", 1, agora(),
                       ("aviso de problemas ativos · " + det)[:300]))
    return tudo_ok


def _wh_entregador(wid):
    ocioso = 0
    while True:
        try:
            w = next((x for x in webhook_lista() if x["id"] == wid), None)
            if not w or not w["ativo"]:
                with _db_lock, closing(conectar()) as c, c:
                    c.execute("UPDATE webhook_saida SET status='descartado', detalhe='destino removido ou desativado', ultimo=? WHERE webhook_id=? AND status='pendente'",
                              (agora(), wid))
                return
            ent, st = w["entrega"], wh_dest_estado(wid)
            with closing(conectar()) as c:
                pend = [dict(r) for r in c.execute("SELECT id, msg, criado_e FROM webhook_saida WHERE webhook_id=? AND status='pendente' ORDER BY id", (wid,))]
            if st["estado"] == "fora":
                if time.time() - st["sonda"] < WH_SONDA_SEG:  # espera a próxima sondagem (os novos aguardam até lá, no máximo 1 min)
                    time.sleep(2)
                    continue
                st["sonda"] = time.time()
                if not pend:  # nada para mandar: a sondagem é o próprio aviso de problemas ativos (sem mensagem de teste)
                    res = wh_aviso_ativos(w, st["desde"], registrar_falha=False) if ent["aviso_ativos"] else None
                    if res:
                        st.update(estado="instavel", desde=None, ultimo_ok=time.time(), erro="")
                    elif res is False:
                        st.update(ultima_falha=time.time())
                    else:
                        ocioso += 1
                        if ocioso >= 30:
                            return
                    continue
                antigos, sonda_ev = pend[:-1], pend[-1]  # só o mais recente vira sondagem; os anteriores não são tentados
                _wh_marcar([x["id"] for x in antigos], "nao_enviado", f"Não enviado: destino indisponível ({st['erro'][:120]})", 0)
                ok, det = webhook_enviar(w, json.loads(sonda_ev["msg"]))
                if ok:
                    _wh_marcar([sonda_ev["id"]], "enviado", det, 1)
                    fora_desde = st["desde"]
                    st.update(estado="instavel", desde=None, ultimo_ok=time.time(), erro="")
                    wh_aviso_ativos(w, fora_desde)
                else:
                    _wh_marcar([sonda_ev["id"]], "nao_enviado", f"Não enviado: destino indisponível ({det[:120]})", 1)
                    st.update(erro=det, ultima_falha=time.time())
                continue
            if not pend:
                ocioso += 1
                if ocioso >= 30:  # 1 min sem nada: encerra (o despachante cria outro quando chegar evento)
                    return
                time.sleep(2)
                continue
            ocioso = 0
            r = pend[0]
            limite = ent["tentativas"] * (ent["intervalo"] + 20) + 300
            if time.time() - (r["criado_e"] or 0) > limite:  # ficou parado (ex.: Phantom desligado): não entrega evento velho
                _wh_marcar([r["id"]], "nao_enviado", "Não enviado: evento antigo (o Phantom estava parado)", 0)
                continue
            ok, det, n, definitiva = _wh_tentar(w, json.loads(r["msg"]), ent["tentativas"], ent["intervalo"])
            if ok:
                _wh_marcar([r["id"]], "enviado", det, n)
                st.update(ultimo_ok=time.time(), erro="")
            elif definitiva:
                _wh_marcar([r["id"]], "falhou", det, n)
                st.update(erro=det, ultima_falha=time.time(), estado="instavel")
            else:
                _wh_marcar([r["id"]], "falhou", f"{det} (após {n} tentativa(s))", n)
                st.update(estado="fora", desde=time.time(), erro=det, ultima_falha=time.time(), sonda=time.time())
        except Exception as ex:  # noqa: BLE001
            print(f"entrega webhook {wid}: {ex}", flush=True)
            time.sleep(5)


def wh_saida_manutencao():
    """Retenção: enviados/descartados 7 dias, falhas 30 dias, no máximo 20.000 linhas."""
    with _db_lock, closing(conectar()) as c, c:
        c.execute("DELETE FROM webhook_saida WHERE status IN ('enviado','descartado','nao_enviado') AND criado_e < ?", (time.time() - 7 * 86400,))
        c.execute("DELETE FROM webhook_saida WHERE status='falhou' AND criado_e < ?", (time.time() - 30 * 86400,))
        c.execute("DELETE FROM webhook_saida WHERE id IN (SELECT id FROM webhook_saida WHERE status != 'pendente' ORDER BY id DESC LIMIT -1 OFFSET 20000)")


def trabalhador_webhook():
    prox_syslog = prox_vigia = prox_varre = prox_limpa = 0
    while True:
        batida("webhook")
        try:
            m = _fila_webhook.get(timeout=2)
        except queue.Empty:
            m = None
        try:
            if m:
                for wid in wh_saida_gravar(m):
                    wh_garantir_entregador(wid)
            if time.time() >= prox_varre:  # retoma o que ficou pendente (inclusive depois de reiniciar o Phantom)
                prox_varre = time.time() + 15
                with closing(conectar()) as c:
                    for (wid,) in c.execute("SELECT DISTINCT webhook_id FROM webhook_saida WHERE status='pendente'"):
                        wh_garantir_entregador(wid)
                for wid, st in list(_wh_dest.items()):  # destino fora: continua sondando (aviso de problemas ativos)
                    if st.get("estado") == "fora":
                        wh_garantir_entregador(wid)
            if time.time() >= prox_limpa:
                prox_limpa = time.time() + 3600
                wh_saida_manutencao()
            if time.time() >= prox_syslog:
                prox_syslog = time.time() + 30
                _webhook_syslog_alertas()
            if time.time() >= prox_vigia:
                prox_vigia = time.time() + 60
                _webhook_vigia_coletor()
        except Exception as ex:
            log_erro = f"webhook: {ex}"
            print(log_erro, flush=True)


async def webhooks_api(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    if req.method == "GET":
        ws = webhook_lista()
        with closing(conectar()) as c:
            fila = {r[0]: r[1] for r in c.execute("SELECT webhook_id, COUNT(*) FROM webhook_saida WHERE status='pendente' GROUP BY webhook_id")}
            falhas = {r[0]: r[1] for r in c.execute("SELECT webhook_id, COUNT(*) FROM webhook_saida WHERE status='falhou' AND criado_e > ? GROUP BY webhook_id",
                                                    (time.time() - 86400,))}
        for w in ws:
            w["fila"], w["falhas_24h"] = fila.get(w["id"], 0), falhas.get(w["id"], 0)
            st = wh_dest_estado(w["id"])
            w["destino"] = {"estado": st["estado"], "erro": st["erro"][:200],
                            "desde": datetime.fromtimestamp(st["desde"], FUSO).strftime("%Y-%m-%d %H:%M:%S") if st.get("desde") else None}
            u = w.pop("url")
            w["url_mascara"] = re.sub(r"^(https?://[^/]+).*$", r"\1/…", u)
            w["estado"] = _webhook_estado.get(w["id"])
        return j({"ok": True, "webhooks": ws, "formatos": WEBHOOK_FORMATOS, "eventos": WEBHOOK_EVENTOS, "env_prefixo": WH_ENV_PREFIXO,
                  "env_definidas": sorted(k for k in os.environ if k.startswith(WH_ENV_PREFIXO))})
    d = await corpo(req)
    if d.get("remover"):
        with _db_lock, closing(conectar()) as c, c:
            r = c.execute("SELECT nome FROM webhooks WHERE id=?", (int(d["remover"]),)).fetchone()
            c.execute("DELETE FROM webhooks WHERE id=?", (int(d["remover"]),))
        auditar(req, "webhook", "removeu um webhook", r["nome"] if r else "", {})
        return j({"ok": True})
    if "ativar" in d:  # chave Ativo/Desativado da lista de conectores
        ativo = 1 if d.get("ativo") else 0
        with _db_lock, closing(conectar()) as c, c:
            r = c.execute("SELECT nome FROM webhooks WHERE id=?", (int(d["ativar"]),)).fetchone()
            if not r:
                return erro("Conector não encontrado.", 404)
            c.execute("UPDATE webhooks SET ativo=? WHERE id=?", (ativo, int(d["ativar"])))
        _wh_dest.pop(int(d["ativar"]), None)
        auditar(req, "webhook", ("ativou" if ativo else "desativou") + " um conector", r["nome"], {})
        return j({"ok": True, "ativo": bool(ativo)})
    nome = str(d.get("nome") or "").strip()[:60]
    url = str(d.get("url") or "").strip()
    formato = d.get("formato") if d.get("formato") in WEBHOOK_FORMATOS else "teams"
    eventos = [e for e in (d.get("eventos") or []) if e in WEBHOOK_EVENTOS]
    if not nome:
        return erro("Informe um nome.")
    http = {}
    if formato == "http":
        http, msg = wh_http_validar(d.get("http") or {})
        if msg:
            return erro(msg)
    ent = d.get("entrega") or {}
    try:
        tent, intv = int(ent.get("tentativas", 3)), int(ent.get("intervalo", 10))
    except (TypeError, ValueError):
        return erro("Tentativas e intervalo precisam ser números.")
    if not 1 <= tent <= 10:
        return erro("Tentativas: informe um valor entre 1 e 10.")
    if not 1 <= intv <= 3600:
        return erro("Intervalo entre tentativas: informe um valor entre 1 e 3600 segundos.")
    entrega = {"tentativas": tent, "intervalo": intv, "aviso_ativos": bool(ent.get("aviso_ativos", True))}
    wid = int(d.get("id") or 0)
    if url and not re.fullmatch(r"https?://\S{4,2000}", url):
        return erro("URL inválida. Use o endereço completo do webhook (https://...).")
    if not wid and not url:
        return erro("Informe a URL do webhook.")
    with _db_lock, closing(conectar()) as c, c:
        if wid:
            if url:
                c.execute("UPDATE webhooks SET nome=?, url=?, formato=?, eventos=?, ativo=?, http=?, entrega=? WHERE id=?",
                          (nome, url, formato, json.dumps(eventos), 1 if d.get("ativo", True) else 0, json.dumps(http, ensure_ascii=False), json.dumps(entrega), wid))
            else:  # URL em branco na edição = mantém a atual
                c.execute("UPDATE webhooks SET nome=?, formato=?, eventos=?, ativo=?, http=?, entrega=? WHERE id=?",
                          (nome, formato, json.dumps(eventos), 1 if d.get("ativo", True) else 0, json.dumps(http, ensure_ascii=False), json.dumps(entrega), wid))
        else:
            wid = c.execute("INSERT INTO webhooks(nome, url, formato, eventos, ativo, criado, http, entrega) VALUES(?,?,?,?,?,?,?,?)",
                            (nome, url, formato, json.dumps(eventos), 1 if d.get("ativo", True) else 0, agora(), json.dumps(http, ensure_ascii=False), json.dumps(entrega))).lastrowid
    _wh_dest.pop(wid, None)  # configuração nova: recomeça como OK
    auditar(req, "webhook", "salvou um webhook", nome, {"formato": formato, "eventos": eventos, **({"metodo": http["metodo"], "auth": http["auth"]} if http else {})})
    return j({"ok": True, "id": wid})


async def webhooks_saida(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    q = req.query_params
    onde, args = [], []
    if q.get("status") in ("pendente", "enviado", "falhou", "descartado", "nao_enviado"):
        onde.append("status=?"); args.append(q["status"])
    if q.get("webhook_id", "").isdigit():
        onde.append("webhook_id=?"); args.append(int(q["webhook_id"]))
    with closing(conectar()) as c:
        rs = [dict(r) for r in c.execute("SELECT id, webhook_id, evento, titulo, criado, status, tentativas, proxima, ultimo, detalhe FROM webhook_saida"
                                         + (" WHERE " + " AND ".join(onde) if onde else "") + " ORDER BY id DESC LIMIT 300", args)]
        cont = {r["status"]: r["n"] for r in c.execute("SELECT status, COUNT(*) AS n FROM webhook_saida" + (" WHERE webhook_id=?" if q.get("webhook_id", "").isdigit() else "")
                                                       + " GROUP BY status", [int(q["webhook_id"])] if q.get("webhook_id", "").isdigit() else [])}
    for r in rs:
        r["proxima_txt"] = datetime.fromtimestamp(r["proxima"], FUSO).strftime("%H:%M:%S") if r["status"] == "pendente" and r["proxima"] > time.time() else ""
        r.pop("proxima", None)
    return j({"ok": True, "itens": rs, "contagem": cont})


async def webhooks_saida_reenviar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    with _db_lock, closing(conectar()) as c, c:
        if d.get("id"):
            cur = c.execute("UPDATE webhook_saida SET status='pendente', tentativas=0, proxima=?, criado_e=?, detalhe='reenvio solicitado' WHERE id=? AND status IN ('falhou','descartado','nao_enviado')",
                            (time.time(), time.time(), int(d["id"])))
        else:
            wid = int(d.get("webhook_id") or 0)
            cur = c.execute("UPDATE webhook_saida SET status='pendente', tentativas=0, proxima=?, criado_e=?, detalhe='reenvio solicitado' WHERE status='falhou'"
                            + (" AND webhook_id=?" if wid else ""), (time.time(), time.time(), *([wid] if wid else [])))
        n = cur.rowcount
        wids = [r[0] for r in c.execute("SELECT DISTINCT webhook_id FROM webhook_saida WHERE status='pendente'")]
    for wid in wids:
        wh_garantir_entregador(wid)
    auditar(req, "webhook", "reenviou eventos", f"{n} evento(s)", {})
    return j({"ok": True, "n": n})


async def webhooks_previa(req):
    """Mostra a requisição que seria enviada (com um evento de exemplo), sem revelar tokens."""
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    h = wh_http_cfg(d.get("http"))
    ex = next(x for x in webhook_exemplos(req.state.usuario["usuario"]) if x["evento"] == (d.get("evento") or "link"))
    try:
        metodo, cab, txt = wh_http_montar({"http": h}, {**ex, "quando": agora()}, revelar=False)
    except ValueError as e:
        return erro(str(e))
    if "json" in h["content_type"].lower():
        try:
            txt = json.dumps(json.loads(txt), ensure_ascii=False, indent=2)
        except ValueError:
            pass
    return j({"ok": True, "metodo": metodo, "cabecalhos": cab, "corpo": txt, "exemplo": ex["titulo"]})


async def webhooks_testar(req):
    if (m := so_admin(req)):
        return erro(m, 403)
    d = await corpo(req)
    w = next((x for x in webhook_lista() if x["id"] == int(d.get("id") or 0)), None)
    if not w:
        return erro("Webhook não encontrado.")
    m = {"evento": "teste", "titulo": "Teste do Phantom", "texto": f"Mensagem de teste enviada por {req.state.usuario['usuario']}.", "sev": "ok",
         "campos": {"Webhook": w["nome"], "Formato": WEBHOOK_FORMATOS.get(w["formato"], w["formato"])}, "quando": agora()}
    if d.get("exemplos"):  # manda um exemplo de cada tipo de mensagem (para ver o visual no destino)
        def todos():
            res = []
            for x in webhook_exemplos(req.state.usuario["usuario"]):
                res.append(webhook_enviar(w, {**x, "quando": agora()}))
                time.sleep(1.2)  # não estourar o limite de envio do Discord/Teams
            return all(r[0] for r in res), "; ".join(sorted({r[1] for r in res}))
        ok, det = await run_in_threadpool(todos)
        return j({"ok": ok, "detalhe": det, **({} if ok else {"erro": f"O webhook recusou parte das mensagens ({det})."})})
    ok, det = await run_in_threadpool(webhook_enviar, w, m)
    st = wh_dest_estado(w["id"])
    if ok and st["estado"] == "fora":
        fora_desde = st["desde"]
        st.update(estado="instavel", desde=None, ultimo_ok=time.time(), erro="")
        threading.Thread(target=wh_aviso_ativos, args=(w, fora_desde), daemon=True, name=f"aviso-{w['id']}").start()
    return j({"ok": ok, "detalhe": det, **({} if ok else {"erro": f"O webhook não aceitou a mensagem ({det})."})})



routes = [
    Route("/", index), Route("/health", health),
    Route("/manifest.webmanifest", manifest), Route("/apple-touch-icon.png", touch_icon),
    Route("/api/estado", estado), Route("/api/dashboard", dashboard), Route("/api/atividade", atividade), Route("/api/catalogo", catalogo),
    Route("/api/catalogo", catalogo_add, methods=["POST"]),
    Route("/api/catalogo/{id:int}", catalogo_del, methods=["DELETE"]),
    Route("/api/catalogo/nativo", catalogo_nativo_del, methods=["DELETE"]),
    Route("/api/auth", auth_check, methods=["POST"]),
    Route("/api/grupos", grupo_criar, methods=["POST"]),
    Route("/api/grupos/{id:int}", grupo_alterar, methods=["PUT"]),
    Route("/api/grupos/{id:int}", grupo_apagar, methods=["DELETE"]),
    Route("/api/circuitos", circuito_criar, methods=["POST"]),
    Route("/api/circuitos/{id:int}", circuito_ler),
    Route("/api/circuitos/{id:int}", circuito_alterar, methods=["PUT"]),
    Route("/api/circuitos/{id:int}", circuito_apagar, methods=["DELETE"]),
    Route("/api/circuitos/{id:int}/comutar", comutar, methods=["POST"]),
    Route("/api/circuitos/{id:int}/testar", testar, methods=["POST"]),
    Route("/api/circuitos/{id:int}/teste", circuito_teste, methods=["GET", "POST"]),
    Route("/api/historico", historico),
    Route("/api/sessao", sessao), Route("/api/login", login, methods=["POST"]), Route("/api/setup", setup, methods=["POST"]),
    Route("/api/logout", logout, methods=["POST"]), Route("/api/minha-senha", minha_senha, methods=["POST"]),
    Route("/api/login/mfa", login_mfa, methods=["POST"]), Route("/api/meu-mfa", meu_mfa), Route("/api/meu-mfa/trocar", meu_mfa_trocar, methods=["POST"]),
    Route("/api/mfa", mfa_lista), Route("/api/mfa/{usuario}/resetar", mfa_resetar, methods=["POST"]),
    Route("/api/usuarios", usuarios_listar), Route("/api/usuarios", usuario_criar, methods=["POST"]),
    Route("/api/usuarios/{id:int}", usuario_alterar, methods=["PUT"]),
    Route("/api/usuarios/{id:int}", usuario_apagar, methods=["DELETE"]),
    Route("/api/auth/config", auth_config), Route("/api/auth/config", auth_config_salvar, methods=["PUT"]),
    Route("/api/auth/testar", auth_testar, methods=["POST"]),
    Route("/api/backup/baixar", backup_baixar), Route("/api/backup/lista", backup_lista),
    Route("/api/backup/agora", backup_agora, methods=["POST"]),
    Route("/api/backup/arquivo/{nome}", backup_arquivo), Route("/api/backup/arquivo/{nome}", backup_apagar, methods=["DELETE"]),
    Route("/api/backup/previa", backup_previa, methods=["POST"]),
    Route("/api/backup/restaurar", backup_restaurar, methods=["POST"]),
    Route("/api/auditoria", auditoria_lista),
    Route("/api/syslog/config", syslog_config), Route("/api/syslog/config", syslog_config_salvar, methods=["PUT"]),
    Route("/api/syslog/testar", syslog_testar, methods=["POST"]),
    Route("/api/sftp/config", sftp_config), Route("/api/sftp/config", sftp_config_salvar, methods=["PUT"]),
    Route("/api/sftp/testar", sftp_testar_rota, methods=["POST"]), Route("/api/sftp/confiar", sftp_confiar, methods=["POST"]),
    Route("/api/sftp/enviar", sftp_enviar_rota, methods=["POST"]),
    Route("/api/links/exportar", links_exportar),
    *[r for t in LISTAS for r in (Route(f"/api/{t}", lista_itens), Route(f"/api/{t}", lista_criar, methods=["POST"]),
                                  Route(f"/api/{t}/{{id:int}}", lista_renomear, methods=["PUT"]),
                                  Route(f"/api/{t}/{{id:int}}", lista_apagar, methods=["DELETE"]))],
    Route("/api/bloqueios", bloqueios_config), Route("/api/bloqueios", bloqueios_salvar, methods=["PUT"]),
    Route("/api/bloqueios/testar", bloqueios_testar, methods=["POST"]),
    Route("/api/dangerzone/entrar", dz_entrar, methods=["POST"]), Route("/api/dangerzone/sair", dz_sair, methods=["POST"]),
    Route("/api/sessoes", sessoes_lista), Route("/api/sessoes/{sid}", sessao_encerrar, methods=["DELETE"]),
    Route("/api/sessoes/encerrar-outras", sessoes_encerrar_outras, methods=["POST"]),
    Route("/api/sessoes/config", sessoes_config_salvar, methods=["PUT"]),
    Route("/api/acesso", acl_config), Route("/api/acesso", acl_salvar, methods=["PUT"]),
    Route("/api/tls", tls_status), Route("/api/tls/previa", tls_previa, methods=["POST"]),
    Route("/api/tls/aplicar", tls_aplicar, methods=["POST"]), Route("/api/tls/remover", tls_remover, methods=["POST"]),
    Route("/api/x", api_lista_externa), Route("/api/x/openapi.json", api_openapi), Route("/api/x/docs", api_docs),
    Route("/api/x/logs/{rota}", logs_api), Route("/api/x/dominios", dom_api_externa), Route("/api/x/syslog/{rota}", syslog_api, methods=["GET", "POST"]), Route("/api/x/{slug}", api_externa, methods=["POST"]),
    Route("/api/apis", apis_listar), Route("/api/apis/chamadas", apis_chamadas), Route("/api/logs-api", logs_api_config, methods=["GET", "POST"]), Route("/api/apis", apis_criar, methods=["POST"]),
    Route("/api/apis/{id:int}", apis_alterar, methods=["PUT"]), Route("/api/apis/{id:int}", apis_apagar, methods=["DELETE"]),
    Route("/api/apis/{id:int}/testar", apis_testar, methods=["POST"]), Route("/api/apis/{id:int}/ativo", apis_ativar, methods=["POST"]),
    Route("/api/apis/tokens", apis_tokens), Route("/api/apis/tokens", apis_token_criar, methods=["POST"]),
    Route("/api/apis/tokens/{id:int}/revogar", apis_token_revogar, methods=["POST"]),
    Route("/api/dns", dns_info), Route("/api/dns/zonas", dns_zonas), Route("/api/dns/registros", dns_lista), Route("/api/dns/exportar", dns_exportar, methods=["POST"]), Route("/api/dns/nslookup", dns_nslookup, methods=["POST"]),
    Route("/api/dns/historico", dns_historico), Route("/api/dns/statistics", dns_statistics), Route("/api/dns/calendario", dns_calendario), Route("/api/dns/painel", dns_painel), Route("/api/dns/registro", dns_alterar, methods=["POST"]),
    Route("/api/dns/servidores", dns_servidor_criar, methods=["POST"]), Route("/api/dns/servidores/{id:int}", dns_servidor_apagar, methods=["DELETE"]),
    Route("/api/dns/servidores/{id:int}", dns_servidor_editar, methods=["PUT"]),
    Route("/api/dns/servidores/{id:int}/testar", dns_servidor_testar, methods=["POST"]),
    Route("/api/f5", f5_lista_devices), Route("/api/f5/historico", f5_historico), Route("/api/f5/devices", f5_device_criar, methods=["POST"]),
    Route("/api/f5/devices/{id:int}", f5_device_alterar, methods=["PUT"]), Route("/api/f5/devices/{id:int}", f5_device_apagar, methods=["DELETE"]),
    Route("/api/f5/devices/{id:int}/login", f5_login_rota, methods=["POST"]), Route("/api/f5/devices/{id:int}/status", f5_status_rota, methods=["POST"]),
    Route("/api/f5/devices/{id:int}/listas", f5_listas_rota), Route("/api/f5/devices/{id:int}/sync", f5_sync, methods=["POST"]),
    Route("/api/f5/validar", f5_validar_rota, methods=["POST"]),
    Route("/api/f5/mudancas", f5_mudanca_criar, methods=["POST"]), Route("/api/f5/mudancas/{id:int}", f5_mudanca_ver),
    Route("/api/f5/mudancas/{id:int}", f5_mudanca_salvar, methods=["PUT"]), Route("/api/f5/mudancas/{id:int}", f5_mudanca_apagar, methods=["DELETE"]),
    Route("/api/f5/mudancas/{id:int}/revisar", f5_revisar, methods=["POST"]), Route("/api/f5/mudancas/{id:int}/aplicar", f5_aplicar, methods=["POST"]),
    Route("/api/syslog/dashboard", syslog_dashboard), Route("/api/syslog/bgp", syslog_bgp), Route("/api/syslog/bgp/ack", syslog_bgp_ack, methods=["POST"]), Route("/api/syslog/silencio/ack", syslog_silencio_ack, methods=["POST"]), Route("/api/syslog/flapping", syslog_flapping), Route("/api/syslog/eventos", syslog_eventos), Route("/api/syslog/ultimas", syslog_ultimas), Route("/api/syslog/equipamentos", syslog_equipamentos), Route("/api/syslog/api", syslog_api_config, methods=["GET", "POST"]), Route("/api/syslog/busca", syslog_busca),
    Route("/api/links/dash", links_dash), Route("/api/links/linha", links_linha), Route("/api/links/sla", links_sla),
    Route("/api/links/exportar-status", links_exportar_status), Route("/api/links/rodada", links_rodada_api, methods=["POST"]), Route("/api/links/monitor", links_monitor_api, methods=["GET", "POST"]),
    Route("/api/links/manutencao", links_manutencao_api, methods=["GET", "POST"]),
    Route("/api/links/manutencao/{id:int}", links_manutencao_del, methods=["DELETE"]),
    Route("/api/objetos/localidades", objetos_localidades, methods=["GET", "POST"]),
    Route("/api/objetos/localidades/{id:int}", objetos_localidade_del, methods=["DELETE"]),
    Route("/api/objetos/modelo-chamado", objetos_modelo, methods=["GET", "POST"]),
    Route("/api/webhooks", webhooks_api, methods=["GET", "POST"]), Route("/api/webhooks/testar", webhooks_testar, methods=["POST"]), Route("/api/webhooks/previa", webhooks_previa, methods=["POST"]),
    Route("/api/webhooks/saida", webhooks_saida), Route("/api/webhooks/saida/reenviar", webhooks_saida_reenviar, methods=["POST"]),
    Route("/api/saude", saude_api),
    Route("/api/lg", lg_api), Route("/api/lg/atualizar", lg_atualizar_api, methods=["POST"]), Route("/api/lg/coleta", lg_coleta_api), Route("/api/lg/consulta", lg_consulta_api), Route("/api/lg/historico", lg_historico_api), Route("/api/lg/asn", lg_asn_api), Route("/api/lg/mapa", lg_mapa_api), Route("/api/lg/instante", lg_instante_api),
    Route("/api/lg/comparar", lg_comparar_api), Route("/api/lg/momento", lg_momento_api),
    Route("/api/lg/config", lg_config_api, methods=["GET", "POST"]),
    Route("/api/ferramentas/executar", ferr_executar_api, methods=["POST"]), Route("/api/ferramentas/job/{jid}", ferr_job_api), Route("/api/ferramentas/job/{jid}/parar", ferr_parar_api, methods=["POST"]), Route("/api/ferramentas/dns", ferr_dns_api, methods=["GET", "POST"]), Route("/api/ferramentas/mtr", ferr_mtr_api, methods=["POST"]), Route("/api/ferramentas/mtr/{jid}", ferr_mtr_job_api, methods=["GET", "POST"]), Route("/api/ferramentas/multiping", ferr_mping_api, methods=["POST"]), Route("/api/ferramentas/multiping/{jid}", ferr_mping_job_api, methods=["GET", "POST"]), Route("/api/ferramentas/ipsheet", ferr_ipsheet_api, methods=["POST"]), Route("/api/ferramentas/ipsheet/{jid}", ferr_ipsheet_job_api, methods=["GET", "POST"]), Route("/api/ferramentas/ipsheet/{jid}/xlsx", ferr_ipsheet_xlsx_api), Route("/api/ferramentas/whois", ferr_whois_api, methods=["POST"]), Route("/api/ferramentas/util", ferr_util_api, methods=["POST"]), Route("/api/ferramentas/interfaces", ferr_interfaces_api), Route("/api/ferramentas/mcast", ferr_mc_api, methods=["POST"]), Route("/api/ferramentas/mcast/{jid}", ferr_mc_job_api, methods=["GET", "POST"]),
    Route("/api/aci/bgp", aci_bgp_api), Route("/api/aci/inventario", aci_inv_api), Route("/api/aci/portas", aci_portas_api), Route("/api/aci/exportar", aci_exportar_api, methods=["POST"]), Route("/api/aci/mudancas", aci_mudancas_api), Route("/api/busca", busca_api), Route("/api/equinix/dashboard", eqx_dashboard_api), Route("/api/equinix/coletar", eqx_coletar_api, methods=["POST"]), Route("/api/equinix/config", eqx_config_api, methods=["GET", "POST"]), Route("/api/equinix/energia", eqx_energia_api), Route("/api/equinix/mapas", eqx_mapas_api, methods=["GET", "POST"]), Route("/api/equinix/mapa/{mid:int}", eqx_mapa_api, methods=["GET", "DELETE"]), Route("/api/equinix/temperatura", eqx_temperatura_api), Route("/api/aci/resumo", aci_resumo_api), Route("/api/aci/interfaces24h", aci_if_24h_api), Route("/api/aci/transceivers", aci_trx_api), Route("/api/aci/interfaces", aci_if_api), Route("/api/aci/health", aci_saude_api), Route("/api/aci/dashboard", aci_dash_api), Route("/api/aci/switch", aci_switch_api), Route("/api/aci/switches", aci_switches_api), Route("/api/aci/fabrics", aci_fabrics_api, methods=["GET", "POST"]),
    Route("/api/dominios", dom_api), Route("/api/dominios/atualizar", dom_atualizar_api, methods=["POST"]), Route("/api/dominios/coleta", dom_coleta_api), Route("/api/dominios/salvar", dom_salvar_api, methods=["POST"]), Route("/api/dominios/remover", dom_remover_api, methods=["POST"]), Route("/api/dominios/importar", dom_importar_api, methods=["POST"]), Route("/api/dominios/exportar", dom_exportar_api), Route("/api/dominios/config", dom_config_api, methods=["GET", "POST"]),
    Route("/api/cloud", cloud_api), Route("/api/cloud/atualizar", cloud_atualizar_api, methods=["POST"]), Route("/api/cloud/coleta", cloud_coleta_api),
    Route("/api/cloud/ack", cloud_ack_api, methods=["POST"]), Route("/api/cloud/config", cloud_config_api, methods=["GET", "POST"]),
    Route("/api/syslog/graylog", syslog_graylog, methods=["GET", "POST"]), Route("/api/syslog/graylog/testar", syslog_graylog_testar, methods=["POST"]),
    Route("/api/syslog/graylog/busca", syslog_graylog_busca),
    Route("/api/syslog/regras", syslog_regras), Route("/api/syslog/regras", syslog_regra_salvar, methods=["POST"]),
    Route("/api/syslog/regras/{id:int}/ligar", syslog_regra_ligar, methods=["POST"]), Route("/api/syslog/regras/{id:int}", syslog_regra_apagar, methods=["DELETE"]),
    Route("/api/syslog/regras/testar", syslog_regra_testar, methods=["POST"]), Route("/api/syslog/regras/simular", syslog_regra_simular, methods=["POST"]), Route("/api/syslog/categorias", syslog_categorias, methods=["GET", "POST"]), Route("/api/syslog/coletor", syslog_rx_config, methods=["GET", "POST"]),
    Route("/api/f5/planilha/modelo", f5_planilha_modelo), Route("/api/f5/planilha", f5_planilha_ler, methods=["POST"]),
    Mount("/static", StaticFiles(directory=BASE / "static"), name="static"),
]

def _instancia_unica():
    """Garante um único processo do Phantom por pasta de dados: com 2 processos (ou uvicorn --workers > 1)
    os trabalhadores duplicariam (cada link testado 2 vezes, cada evento enviado em dobro)."""
    global _ARQ_TRAVA
    _ARQ_TRAVA = open(DATA / "phantom.trava", "a+")
    try:
        if os.name == "nt":
            import msvcrt
            _ARQ_TRAVA.seek(0)
            msvcrt.locking(_ARQ_TRAVA.fileno(), msvcrt.LK_NBLCK, 1)
        else:
            import fcntl
            fcntl.flock(_ARQ_TRAVA.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        return True
    except OSError:
        return False


_SO_CLI = len(sys.argv) >= 2 and sys.argv[1] == "--resetar-mfa"
if not _instancia_unica() and not _SO_CLI:
    print("ERRO: já existe outro processo do Phantom usando esta pasta de dados (" + str(DATA) + "). "
          "Feche o outro (ou o serviço) antes. O Phantom deve rodar com um único processo (sem --workers).", flush=True)
    raise SystemExit(4)

iniciar_banco()
if _tls_erro_inicio:
    auditar(None, "certificado", "certificado HTTPS guardado não abriu — subiu em HTTP", "", {"erro": _tls_erro_inicio[:300]}, resultado="falhou", usuario="sistema", sev="erro")
syslog_semear()
syslog_semear_categorias()
webhook_tabela()
links_tabelas()
cloud_tabela()
lg_tabelas()
lg_hist_tabelas()
dom_tabela()
if not _SO_CLI:  # comando de linha (--resetar-mfa) não sobe os trabalhadores
    threading.Thread(target=agendador_backup, daemon=True, name="backup-diario").start()
    threading.Thread(target=trabalhador_syslog, daemon=True, name="syslog").start()
    threading.Thread(target=agendador_dns_stats, daemon=True, name="dns-stats").start()
    threading.Thread(target=syslog_supervisor, daemon=True, name="syslog-supervisor").start()
    threading.Thread(target=trabalhador_webhook, daemon=True, name="webhook").start()
    threading.Thread(target=trabalhador_links, daemon=True, name="links-monitor").start()
    threading.Thread(target=trabalhador_cloud, daemon=True, name="cloud").start()
    threading.Thread(target=trabalhador_lg, daemon=True, name="looking-glass").start()
    threading.Thread(target=trabalhador_dominios, daemon=True, name="dominios").start()
    threading.Thread(target=trabalhador_aci_inv, daemon=True, name="aci-inventario").start()
    threading.Thread(target=trabalhador_equinix, daemon=True, name="equinix").start()
app = Starlette(routes=routes, middleware=[Middleware(Autenticacao)])

if __name__ == "__main__":
    import sys
    if len(sys.argv) == 3 and sys.argv[1] == "--resetar-mfa":
        sys.exit(mfa_resetar_cli(sys.argv[2]))
    print(f"Phantom em {'https' if TLS_ATIVO else 'http'}://0.0.0.0:{PORTA}", flush=True)
    uvicorn.run(app, **parametros_servidor())
