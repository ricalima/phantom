@echo off
chcp 65001 >nul
title Phantom
cd /d "%~dp0"
if not exist "python\python.exe" (
  echo.
  echo  Falta o Python portatil na pasta "python".
  echo  1. Baixe no python.org: Windows embeddable package ^(64-bit^) do Python 3.13
  echo     https://www.python.org/downloads/windows/
  echo  2. Descompacte o .zip DENTRO da pasta "python" desta pasta
  echo     ^(tem que ficar python\python.exe^)
  echo  3. Rode este arquivo de novo.
  echo.
  pause
  exit /b 1
)
:inicio
"python\python.exe" iniciar.py
if errorlevel 3 if not errorlevel 4 (
  echo  Reiniciando para aplicar o certificado...
  timeout /t 2 >nul
  goto inicio
)
echo.
echo  O Phantom parou. Veja a mensagem acima.
pause
