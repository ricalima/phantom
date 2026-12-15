"""Healthcheck do container: responde em HTTPS (com certificado importado) ou HTTP."""
import os
import ssl
import sys
import urllib.request

porta = os.environ.get("PORTA", "8797")
for url, ctx in ((f"https://127.0.0.1:{porta}/health", ssl._create_unverified_context()), (f"http://127.0.0.1:{porta}/health", None)):
    try:
        urllib.request.urlopen(url, context=ctx, timeout=4)
        sys.exit(0)
    except Exception:
        pass
sys.exit(1)
