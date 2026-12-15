"""Cadastra dois grupos de EXEMPLO no Phantom (pode rodar mais de uma vez: não duplica).

Uso (PowerShell, na pasta da stack):
  docker compose exec phantom python exemplos.py
Para apagar os exemplos depois: pelo próprio Phantom (editar circuito -> Apagar; grupo vazio -> Apagar grupo).
IPs e interfaces são fictícios: ajuste antes de usar no modo real.
"""
import json
from contextlib import closing

from app import FABRICANTES, agora, conectar

GRUPOS = [
    {"nome": "Internet — Escritório Julieta", "site": "Escritório Julieta · borda internet (exemplo)", "modo": "ativo-standby",
     "circuitos": [
         {"nome": "Link principal", "operadora": "Vivo", "designacao": "VIV-0099812", "velocidade": "1 Gbps",
          "fabricante": "juniper", "host": "10.10.0.1", "equipamento": "mx204-jul", "interface": "xe-0/0/1", "papel": "ativo"},
         {"nome": "Link backup", "operadora": "Claro", "designacao": "CLR-55120", "velocidade": "500 Mbps",
          "fabricante": "juniper", "host": "10.10.0.1", "equipamento": "mx204-jul", "interface": "xe-0/0/2", "papel": "standby"},
     ]},
    {"nome": "Internet — Escritório SPCT", "site": "Escritório SPCT · borda internet (exemplo)", "modo": "ativo-standby",
     "circuitos": [
         {"nome": "Link principal", "operadora": "Embratel", "designacao": "EBT-4471-A", "velocidade": "1 Gbps",
          "fabricante": "cisco_ios", "host": "10.20.0.1", "equipamento": "isr4451-spct", "interface": "GigabitEthernet0/0/0", "papel": "ativo"},
         {"nome": "Link backup", "operadora": "TIM", "designacao": "TIM-77310", "velocidade": "500 Mbps",
          "fabricante": "cisco_ios", "host": "10.20.0.1", "equipamento": "isr4451-spct", "interface": "GigabitEthernet0/0/1", "papel": "standby"},
     ]},
]

with closing(conectar()) as c, c:
    for g in GRUPOS:
        if c.execute("SELECT 1 FROM grupos WHERE nome=?", (g["nome"],)).fetchone():
            print("já existe:", g["nome"])
            continue
        gid = c.execute("INSERT INTO grupos(nome, site, modo, ordem) VALUES(?,?,?, (SELECT COALESCE(MAX(ordem),0)+1 FROM grupos))",
                        (g["nome"], g["site"], g["modo"])).lastrowid
        for x in g["circuitos"]:
            f = FABRICANTES[x["fabricante"]]
            c.execute("INSERT INTO circuitos(grupo_id, nome, operadora, designacao, velocidade, fabricante, host, porta, equipamento,"
                      " interface, papel, ligado, cmds_desligar, cmds_religar, criado, alterado) VALUES(?,?,?,?,?,?,?,22,?,?,?,1,?,?,?,?)",
                      (gid, x["nome"], x["operadora"], x["designacao"], x["velocidade"], x["fabricante"], x["host"], x["equipamento"],
                       x["interface"], x["papel"], json.dumps(f["desligar"]), json.dumps(f["religar"]), agora(), agora()))
        print("criado:", g["nome"], f"({len(g['circuitos'])} circuitos)")
