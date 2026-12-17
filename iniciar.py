r"""Inicia o Phantom sem Docker e sem instalar nada (versão em arquivos soltos).

Na primeira vez (ou quando o pacotes.dat mudar) descompacta sozinho as bibliotecas (pacotes\) e os ícones
(static\) que vêm dentro do pacotes.dat. Usa o Python portátil da pasta python\ (o "Windows embeddable package"
do python.org, só descompactado). Dados em dados\ (banco SQLite e backups).
Configuração: arquivo .env ou env.txt nesta pasta (CHAVE=valor). Rodar: "Iniciar Phantom.bat".
"""
import hashlib
import os
import shutil
import sys
import zipfile
from pathlib import Path

BASE = Path(__file__).resolve().parent
PACOTE = BASE / "pacotes.dat"
MARCA = BASE / "pacotes" / ".versao"


def preparar_pacotes():
    if not PACOTE.exists():
        if (BASE / "pacotes").is_dir():
            return
        sys.exit("Falta o arquivo pacotes.dat nesta pasta (bibliotecas do Phantom).")
    h = hashlib.sha256(PACOTE.read_bytes()).hexdigest()
    if MARCA.exists() and MARCA.read_text().strip() == h:
        return
    print("Preparando as bibliotecas do Phantom (na 1ª vez ou quando o pacotes.dat muda, ~30 s)...", flush=True)
    if (BASE / "pacotes").is_dir():  # versão nova: apaga a pasta antiga para não sobrar biblioteca velha
        shutil.rmtree(BASE / "pacotes")
    with zipfile.ZipFile(PACOTE) as z:
        for nome in z.namelist():
            destino = (BASE / nome).resolve()
            if not str(destino).startswith(str(BASE)):
                sys.exit("pacotes.dat inválido.")
        z.extractall(BASE)
    MARCA.write_text(h)
    print("Pronto.", flush=True)


preparar_pacotes()
sys.path[:0] = [str(BASE), str(BASE / "pacotes")]

for nome in (".env", "env.txt"):
    env = BASE / nome
    if not env.exists():
        continue
    for linha in env.read_text(encoding="utf-8-sig").splitlines():
        linha = linha.strip()
        if not linha or linha.startswith("#") or "=" not in linha:
            continue
        chave, valor = linha.split("=", 1)
        valor = valor.strip()
        if len(valor) >= 2 and valor[0] == valor[-1] and valor[0] in "'\"":
            valor = valor[1:-1]
        os.environ.setdefault(chave.strip(), valor)

os.environ.setdefault("DATA_DIR", str(BASE / "dados"))
os.environ.setdefault("PHANTOM_SFTP_CHAVE_ARQUIVO", str(BASE / "sftp" / "chave"))
os.environ.setdefault("PORTA", "8797")
os.environ.setdefault("TZ", "America/Sao_Paulo")
Path(os.environ["DATA_DIR"]).mkdir(parents=True, exist_ok=True)

import uvicorn  # noqa: E402
import app  # noqa: E402

if len(sys.argv) == 3 and sys.argv[1] == "--resetar-mfa":  # último recurso: python\python.exe iniciar.py --resetar-mfa USUARIO
    sys.exit(app.mfa_resetar_cli(sys.argv[2]))

params = app.parametros_servidor()
esq = "https" if "ssl_certfile" in params else "http"
porta = params["port"]
print("=" * 60)
print(" PHANTOM rodando (deixe esta janela aberta)")
print(f" Neste computador:  {esq}://127.0.0.1:{porta}")
print(f" Na rede:           {esq}://<IP deste computador>:{porta}")
print(f" Dados: {os.environ['DATA_DIR']}")
print(" Para parar: feche a janela ou Ctrl+C")
print("=" * 60)
uvicorn.run(app.app, **params)
