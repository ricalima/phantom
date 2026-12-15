# Phantom

Plataforma de gerência de equipamentos de rede: **Painel de Links** (circuitos ativo/standby, comutação por SSH em Cisco IOS/IOS-XE e Juniper), login local ou TACACS+ (ISE), logs de comutação e do sistema, backup (com SFTP), syslog, HTTPS com certificado importado, controle de acesso por IP, Danger Zone (comandos bloqueados) e políticas de sessão.

## Rodar no Windows **sem Docker e sem instalar nada**

1. **Baixe este repositório**: botão verde **Code → Download ZIP** e extraia (ou baixe os arquivos um a um).
   Precisa destes arquivos numa pasta só: `app.py`, `index.html`, `exemplos.py`, `iniciar.py`, `Iniciar Phantom.bat`, `pacotes.dat`, `env-exemplo.txt`.
2. **Python portátil** (não instala, não pede administrador): em <https://www.python.org/downloads/windows/> baixe o
   **"Windows embeddable package (64-bit)" do Python 3.13** e descompacte o conteúdo numa pasta `python` dentro da pasta do Phantom.
   Tem que ficar `python\python.exe`.
3. **Configuração (opcional)**: renomeie `env-exemplo.txt` para `env.txt` e ajuste. Sem ele o Phantom sobe em **modo simulação** (não acessa equipamento).
4. **Iniciar**: duplo clique em **`Iniciar Phantom.bat`** (ou `python\python.exe iniciar.py`).
   Na 1ª vez ele descompacta sozinho o `pacotes.dat` (bibliotecas já prontas para Windows 64 bits / Python 3.13) — leva uns 30 s.
   Deixe a janela aberta e acesse <http://127.0.0.1:8797>.
5. **Dados**: banco vazio pede para criar um admin. Para trazer tudo de outra instalação: **Administração › Backup › Restaurar** com o `.json` baixado lá.

Observações
- Dados ficam em `dados\` (banco SQLite + backups). Para mudar de máquina, copie a pasta inteira ou use o backup.
- Só neste computador: `PHANTOM_HOST=127.0.0.1` no `env.txt`. Outra porta: `PORTA=8800`.
- Modo real (`PHANTOM_MODO=real`): o SSH sai **desta** máquina — ela precisa alcançar os equipamentos.
- Controle de acesso por IP fixo no arquivo: `PHANTOM_WHITELIST_IPS=10.33.0.0/16, 192.168.68.76` no `env.txt` (soma com a lista da tela Administração › Controle de acesso).
- Emergência: `PHANTOM_HTTPS=0` (volta para HTTP) e `PHANTOM_WHITELIST=0` (desliga o controle de acesso).

## Rodar com Docker

`compose.yaml` + `Dockerfile` (ajuste o IP de publicação da porta no `compose.yaml`):

```powershell
docker compose up -d --build
```

Detalhes de cada função: `LEIA-ME.txt`.

> Segredos (`.env` / `env.txt`), dados (`dados/`) e o Python portátil (`python/`) **não** vão para o repositório (ver `.gitignore`).
