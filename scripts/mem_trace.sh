#!/usr/bin/env bash
# mem_trace.sh start FILE   : sample memory and swap every 30 s in the background
# mem_trace.sh stop FILE    : stop it and print the peaks
# mem_trace.sh peaks FILE   : print the peaks of an existing trace
set -uo pipefail
cmd=${1:?start|stop|peaks}; file=${2:?trace file}

peaks() {
  awk -F, 'NR>1 { if ($2>u) u=$2; if ($3>s) s=$3; if (min==""||$4<min) min=$4; n++ }
           END { if (!n) { print "no samples"; exit }
                 printf "samples: %d (every 30 s)\npeak RAM in use (MemTotal-MemAvailable): %d MiB\npeak swap in use: %d MiB\nlowest MemAvailable: %d MiB\n", n, u, s, min }' "$file"
}

case "$cmd" in
  start)
    echo "utc,ram_used_mib,swap_used_mib,mem_available_mib,load1" > "$file"
    ( while true; do
        awk -v t="$(date -u +%FT%TZ)" -v l="$(cut -d' ' -f1 /proc/loadavg)" '
          /^MemTotal/ {mt=$2} /^MemAvailable/ {ma=$2} /^SwapTotal/ {st=$2} /^SwapFree/ {sf=$2}
          END { printf "%s,%d,%d,%d,%s\n", t, (mt-ma)/1024, (st-sf)/1024, ma/1024, l }' /proc/meminfo >> "$file"
        sleep 30
      done ) >/dev/null 2>&1 &
    echo $! > "$file.pid"
    ;;
  stop)
    [ -f "$file.pid" ] && kill "$(cat "$file.pid")" 2>/dev/null || true
    peaks
    ;;
  peaks) peaks ;;
esac
