#!/usr/bin/env bash
# Prints what the runner is, frees disk, adds swap, and exports WORK (a big folder) to later steps.
# Facts only: everything it prints goes into the Actions log.
set -uo pipefail

avail_gb() { df -BG --output=avail "$1" 2>/dev/null | tail -n1 | tr -dc '0-9'; }

echo "== machine"
date -u +"%Y-%m-%dT%H:%M:%SZ"
uname -a
grep -m1 'model name' /proc/cpuinfo || true
echo "nproc: $(nproc)"
if grep -qw avx2 /proc/cpuinfo; then echo "avx2: yes"; else echo "avx2: NO (Rattle needs AVX2)"; fi
echo "-- free -g"; free -g
echo "-- df -h (before freeing)"; df -h

echo "== freeing disk"
sudo rm -rf /usr/share/dotnet /opt/ghc /usr/local/lib/android /opt/hostedtoolcache/CodeQL || true
echo "-- df -h (after freeing)"; df -h

echo "== swap"
sudo swapoff -a || true
sudo rm -f /mnt/swapfile 2>/dev/null || true
want=${SWAP_GB:-24}
mnt=$(avail_gb /mnt); root=$(avail_gb /)
mnt=${mnt:-0}; root=${root:-0}
echo "free on /mnt: ${mnt} GB, free on /: ${root} GB, wanted swap: ${want} GB"
if [ "$mnt" -ge 45 ]; then
  WORK=/mnt/work; swapfile=/mnt/swapfile
  size=$(( want < mnt - 22 ? want : mnt - 22 ))
else
  WORK=$HOME/work; swapfile=$HOME/swapfile
  size=$(( want < root - 30 ? want : root - 30 ))
fi
sudo mkdir -p "$WORK" && sudo chown "$(id -u):$(id -g)" "$WORK"
if [ "$size" -ge 4 ]; then
  sudo fallocate -l "${size}G" "$swapfile" && sudo chmod 600 "$swapfile" \
    && sudo mkswap "$swapfile" >/dev/null && sudo swapon "$swapfile" \
    && echo "swap: ${size} GB at $swapfile" || echo "swap: could not be added"
else
  echo "swap: none (not enough free disk)"
fi
echo "-- free -g"; free -g
echo "-- df -h /mnt /"; df -h /mnt / 2>/dev/null || true

mkdir -p "$WORK/logs"
{
  echo "WORK=$WORK"
  echo "RATTLE_DIR=$WORK/src/rattle"
  echo "CASE_OUT=$WORK/logs/case-out"
} >> "${GITHUB_ENV:-/dev/null}"
echo "work folder: $WORK"
