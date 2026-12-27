FROM python:3.13-slim
ENV PYTHONDONTWRITEBYTECODE=1 PYTHONUNBUFFERED=1 DATA_DIR=/data HOME=/tmp
WORKDIR /app
COPY requirements.txt .
RUN pip install --no-cache-dir -r requirements.txt
# ping e traceroute para Ferramentas de rede
RUN apt-get update && apt-get install -y --no-install-recommends iputils-ping traceroute && rm -rf /var/lib/apt/lists/*
RUN useradd -r -u 10008 app && mkdir -p /data && chown app /data
COPY app.py index.html exemplos.py saude.py syslog_coletor.py ./
COPY static ./static
USER app
EXPOSE 8797
HEALTHCHECK --interval=60s --timeout=10s CMD ["python", "saude.py"]
CMD ["python", "app.py"]
