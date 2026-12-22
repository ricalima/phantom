<#
  Gerador de syslog de teste para o Phantom (lab de casa).
  Manda mensagens no formato Cisco IOS e Juniper Junos por UDP, sem instalar nada.

  Exemplos (PowerShell, na pasta do script):
    .\gerador-syslog.ps1                               # misto, 5 msg/s, ate Ctrl+C
    .\gerador-syslog.ps1 -Cenario queda                # simula o link Vivo caindo e voltando
    .\gerador-syslog.ps1 -Cenario carga -PorSegundo 500 -Segundos 30
    .\gerador-syslog.ps1 -Destino 192.168.68.76 -Porta 514

  Se o Windows bloquear o script:
    powershell -ExecutionPolicy Bypass -File .\gerador-syslog.ps1
#>
param(
    [string]$Destino = "192.168.68.76",
    [int]$Porta = 514,
    [ValidateSet("misto", "queda", "carga")]
    [string]$Cenario = "misto",
    [int]$PorSegundo = 5,
    [int]$Segundos = 0          # 0 = roda ate Ctrl+C
)

$ErrorActionPreference = "Stop"
$cultura = [Globalization.CultureInfo]::InvariantCulture
$rnd = New-Object System.Random
$udp = New-Object System.Net.Sockets.UdpClient
$udp.Connect($Destino, $Porta)
$script:seq = 100
$script:enviadas = 0

# ---------------------------------------------------------------- equipamentos do lab
$cisco = @(
    @{ nome = "rt-escritorio"; ifs = @("GigabitEthernet0/1", "GigabitEthernet0/2"); vizinhos = @("10.0.1.2", "10.0.2.2") },
    @{ nome = "rt-operadora";  ifs = @("GigabitEthernet0/1", "GigabitEthernet0/2"); vizinhos = @("10.0.1.1", "10.0.2.1") }
)
$juniper = @(
    @{ nome = "mx-borda"; ifs = @("ge-0/0/1", "ge-0/0/2", "xe-0/1/0"); vizinhos = @("10.0.3.1", "10.0.4.1") }
)
$usuarios = @("admin", "ricardo", "noc", "backup")
$ipsLogin = @("192.168.68.50", "192.168.68.68", "10.10.10.99", "172.16.5.20")

function Escolher($lista) { return $lista[$rnd.Next($lista.Count)] }

function Agora([string]$fmt) { return (Get-Date).ToString($fmt, $cultura) }

# ---------------------------------------------------------------- formatos
function Cisco($eq, [int]$sev, [string]$corpo) {
    # IOS com "logging origin-id hostname": <PRI>seq: host: *Mmm dd HH:mm:ss.fff: %MSG
    $pri = 23 * 8 + $sev        # facility local7
    $script:seq++
    $ts = Agora "MMM dd HH:mm:ss.fff"
    return "<$pri>$($script:seq): $($eq.nome): *$($ts): $corpo"
}

function Junos($eq, [int]$sev, [string]$processo, [string]$corpo) {
    # RFC 3164: <PRI>Mmm dd HH:mm:ss host processo[pid]: MSG
    $pri = 3 * 8 + $sev         # facility daemon
    $ts = Agora "MMM dd HH:mm:ss"
    $pidProc = $rnd.Next(1000, 9999)
    return "<$pri>$ts $($eq.nome) $($processo)[$($pidProc)]: $corpo"
}

# ---------------------------------------------------------------- mensagens soltas
function MsgAleatoria {
    $s = $rnd.Next(100)
    if ($s -lt 30) {
        # ruido comum que nao bate em regra nenhuma (a maior parte do syslog real)
        $eq = Escolher $cisco
        $ruido = @(
            "%SSH-5-SSH2_SESSION: SSH2 Session request from $(Escolher $ipsLogin) (tty = 0) using crypto cipher 'aes256-ctr', hmac 'hmac-sha2-256' Succeeded",
            "%SSH-5-SSH2_CLOSE: SSH2 Session from $(Escolher $ipsLogin) (tty = 0) for user '$(Escolher $usuarios)' using crypto cipher 'aes256-ctr', hmac 'hmac-sha2-256' closed",
            "%CDP-4-NATIVE_VLAN_MISMATCH: Native VLAN mismatch discovered on $(Escolher $eq.ifs) (1), with sw-acesso $(Escolher $eq.ifs) (10).",
            "%SYS-6-LOGGINGHOST_STARTSTOP: Logging to host 192.168.68.76 port 514 started - CLI initiated",
            "%OSPF-5-ADJCHG: Process 1, Nbr 10.255.0.$($rnd.Next(1,9)) on $(Escolher $eq.ifs) from LOADING to FULL, Loading Done"
        )
        return Cisco $eq 6 (Escolher $ruido)
    }
    if ($s -lt 45) {
        $eq = Escolher $juniper
        $ruido = @(
            @("sshd", "Accepted password for $(Escolher $usuarios) from $(Escolher $ipsLogin) port $($rnd.Next(40000,65000)) ssh2"),
            @("mgd", "UI_CMDLINE_READ_LINE: User '$(Escolher $usuarios)', command 'show interfaces terse '"),
            @("chassisd", "CHASSISD_SNMP_TRAP7: SNMP trap generated: FRU power on (jnxFruContentsIndex 7)")
        )
        $r = Escolher $ruido
        return Junos $eq 6 $r[0] $r[1]
    }
    if ($s -lt 60) {
        $eq = Escolher $cisco
        return Cisco $eq 5 "%SYS-5-CONFIG_I: Configured from console by $(Escolher $usuarios) on vty0 ($(Escolher $ipsLogin))"
    }
    if ($s -lt 70) {
        $eq = Escolher $cisco
        return Cisco $eq 4 "%SEC_LOGIN-4-LOGIN_FAILED: Login failed [user: $(Escolher $usuarios)] [Source: $(Escolher $ipsLogin)] [localport: 22] [Reason: Login Authentication Failed] at $(Agora 'HH:mm:ss') UTC Mon Dec 21 2026"
    }
    if ($s -lt 76) {
        $eq = Escolher $juniper
        return Junos $eq 6 "mgd" "UI_COMMIT: User '$(Escolher $usuarios)' requested 'commit' operation (comment: teste)"
    }
    if ($s -lt 82) {
        $eq = Escolher $juniper
        return Junos $eq 4 "sshd" "SSHD_LOGIN_FAILED: Login failed for user '$(Escolher $usuarios)' from host '$(Escolher $ipsLogin)'"
    }
    if ($s -lt 90) {
        $eq = Escolher $cisco
        $ifc = Escolher $eq.ifs
        $estado = Escolher @("down", "up")
        return Cisco $eq 3 "%LINK-3-UPDOWN: Interface $ifc, changed state to $estado"
    }
    if ($s -lt 96) {
        $eq = Escolher $juniper
        $ifc = Escolher $eq.ifs
        if ($rnd.Next(2) -eq 0) {
            return Junos $eq 4 "mib2d" "SNMP_TRAP_LINK_DOWN: ifIndex $($rnd.Next(500,600)), ifAdminStatus up(1), ifOperStatus down(2), ifName $ifc"
        }
        return Junos $eq 6 "mib2d" "SNMP_TRAP_LINK_UP: ifIndex $($rnd.Next(500,600)), ifAdminStatus up(1), ifOperStatus up(1), ifName $ifc"
    }
    if ($s -lt 99) {
        $eq = Escolher $cisco
        $viz = Escolher $eq.vizinhos
        if ($rnd.Next(2) -eq 0) { return Cisco $eq 5 "%BGP-5-ADJCHANGE: neighbor $viz Down Interface flap" }
        return Cisco $eq 5 "%BGP-5-ADJCHANGE: neighbor $viz Up"
    }
    $eq = Escolher $cisco
    return Cisco $eq 1 "%PLATFORM_ENV-1-PWR: Power Supply $($rnd.Next(1,3)) failure detected"
}

# ---------------------------------------------------------------- cenario de queda
function SequenciaQueda {
    # link Vivo (Gi0/1) cai no rt-escritorio, BGP derruba, depois tudo volta
    $eq = $cisco[0]
    $op = $cisco[1]
    $mx = $juniper[0]
    return @(
        @(0,  (Cisco $eq 3 "%LINK-3-UPDOWN: Interface GigabitEthernet0/1, changed state to down")),
        @(0,  (Cisco $op 3 "%LINK-3-UPDOWN: Interface GigabitEthernet0/1, changed state to down")),
        @(1,  (Cisco $eq 5 "%LINEPROTO-5-UPDOWN: Line protocol on Interface GigabitEthernet0/1, changed state to down")),
        @(1,  (Cisco $eq 5 "%BGP-5-ADJCHANGE: neighbor 10.0.1.2 Down Interface flap")),
        @(1,  (Cisco $op 5 "%BGP-5-ADJCHANGE: neighbor 10.0.1.1 Down Interface flap")),
        @(2,  (Junos $mx 4 "rpd" "BGP_STATE_CHANGED_EVENT: bgp_peer_state_change: peer 10.0.3.1 (External AS 65000) changed state from Established to Idle (event RecvNotify)")),
        @(8,  (Cisco $eq 3 "%LINK-3-UPDOWN: Interface GigabitEthernet0/1, changed state to up")),
        @(8,  (Cisco $op 3 "%LINK-3-UPDOWN: Interface GigabitEthernet0/1, changed state to up")),
        @(9,  (Cisco $eq 5 "%LINEPROTO-5-UPDOWN: Line protocol on Interface GigabitEthernet0/1, changed state to up")),
        @(12, (Cisco $eq 5 "%BGP-5-ADJCHANGE: neighbor 10.0.1.2 Up")),
        @(12, (Cisco $op 5 "%BGP-5-ADJCHANGE: neighbor 10.0.1.1 Up"))
    )
}

function Enviar([string]$msg) {
    $bytes = [Text.Encoding]::UTF8.GetBytes($msg)
    [void]$udp.Send($bytes, $bytes.Length)
    $script:enviadas++
}

# ---------------------------------------------------------------- execucao
Write-Host "Gerador de syslog -> ${Destino}:$Porta/udp | cenario: $Cenario" -ForegroundColor Cyan
try {
    if ($Cenario -eq "queda") {
        $inicio = Get-Date
        foreach ($item in (SequenciaQueda)) {
            $espera = $inicio.AddSeconds($item[0]) - (Get-Date)
            if ($espera.TotalMilliseconds -gt 0) { Start-Sleep -Milliseconds ([int]$espera.TotalMilliseconds) }
            Enviar $item[1]
            Write-Host $item[1]
        }
    }
    else {
        if ($Cenario -eq "carga" -and $PorSegundo -eq 5) { $PorSegundo = 200 }
        if ($PorSegundo -lt 1) { $PorSegundo = 1 }
        $mostrar = ($PorSegundo -le 20)
        $relogio = [Diagnostics.Stopwatch]::StartNew()
        $ultimoResumo = 0
        while ($true) {
            $seg = $relogio.Elapsed.TotalSeconds
            if ($Segundos -gt 0 -and $seg -ge $Segundos) { break }
            $devidas = [int][math]::Floor($seg * $PorSegundo)
            while ($script:enviadas -lt $devidas) {
                $m = MsgAleatoria
                Enviar $m
                if ($mostrar) { Write-Host $m }
            }
            if (-not $mostrar -and [int]$seg -gt $ultimoResumo) {
                $ultimoResumo = [int]$seg
                Write-Host ("{0,4}s  {1} mensagens enviadas" -f $ultimoResumo, $script:enviadas)
            }
            Start-Sleep -Milliseconds 20
        }
    }
}
finally {
    $udp.Close()
    Write-Host "Fim: $($script:enviadas) mensagens enviadas." -ForegroundColor Cyan
}
