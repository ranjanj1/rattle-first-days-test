#!/usr/bin/env bash
# run_half.sh first|second PREFIX : runs one half of the official bootstrap (see split_bootstrap.sh), timed.
# Writes $WORK/logs/PREFIX-{mem.csv,start.txt,time.txt,status.txt} and PREFIX.log. Every output line gets a UTC time stamp.
# start.txt holds: started, ended + exit status, duration, CPU model. The exit status of the half is this script's.
set -uo pipefail
half=${1:?first|second}; prefix=${2:?log prefix}
: "${WORK:?}" "${RATTLE_DIR:?}"
logs=$WORK/logs; mkdir -p "$logs"
here=$(cd "$(dirname "$0")" && pwd)

"$here/mem_trace.sh" start "$logs/$prefix-mem.csv"
( while sleep 600; do echo "[heartbeat $(date -u +%T)] $(free -m | awk '/Mem:/{print "ram used="$3" MiB, available="$7" MiB"}'), swap used $(free -m | awk '/Swap:/{print $3}') MiB"; done ) &
heartbeat=$!
trap 'kill $heartbeat 2>/dev/null || true' EXIT

cd "$RATTLE_DIR"
t0=$(date +%s)
{
  date -u +"started %FT%TZ"
  echo "half: $half"
  echo "cpu: $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2- | sed 's/^ //')"
  echo "work: $WORK"
} | tee "$logs/$prefix-start.txt"
/usr/bin/time -v -o "$logs/$prefix-time.txt" "$here/split_bootstrap.sh" "$half" 2>&1 \
  | while IFS= read -r line; do printf '%s %s\n' "$(date -u +%H:%M:%S)" "$line"; done \
  | tee "$logs/$prefix.log"
status=${PIPESTATUS[0]}
t1=$(date +%s); d=$((t1 - t0))
{
  date -u +"ended %FT%TZ, exit status $status"
  printf 'duration: %d s (%d h %02d min %02d s)\n' "$d" $((d / 3600)) $((d % 3600 / 60)) $((d % 60))
} | tee -a "$logs/$prefix-start.txt"
echo "$status" > "$logs/$prefix-status.txt"
echo "$d" > "$logs/$prefix-seconds.txt"
echo "---- /usr/bin/time -v ($half half)"; cat "$logs/$prefix-time.txt" 2>/dev/null || echo "no time file"
echo "---- memory trace ($half half)"; "$here/mem_trace.sh" stop "$logs/$prefix-mem.csv" || true
exit "$status"
