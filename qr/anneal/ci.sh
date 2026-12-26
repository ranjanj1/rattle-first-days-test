#!/usr/bin/env bash
# Ask Anneal to check the same promise and the same proof on three programs: correct, broken, lazy.
# Its own messages are the result. RUNS says how often (3 for the timed round).
cd "$(dirname "$0")" || exit 1
RUNS=$(cat runs 2>/dev/null || echo 1)
OUT="$RUNNER_TEMP/out"; mkdir -p "$OUT"
TC=$(ls -d ~/.cache/anneal/toolchain/*/ | head -1)
{ cargo anneal --version; "$TC/lean/bin/lean" --version; grep -m1 'model name' /proc/cpuinfo; echo "$(nproc) cores"; } | tee "$OUT/machine.txt"
for i in $(seq 1 "$RUNS"); do
  for v in fixed broken lazy; do
    echo "==== $v, run $i"
    /usr/bin/time -v cargo anneal verify --lean-memory-mb 12000 --request $v/request.json --artifacts "$OUT/$v-$i" \
      --receipt-out "$OUT/$v-$i-receipt.json" > "$OUT/$v-$i.log" 2>&1
    grep -v 'CAVEAT\|(kbytes)\|: 0$' "$OUT/$v-$i.log" | head -c 4000
  done
done
# Not part of Anneal's check: Lean directly, for every message on the proof, and two proofs that the promise is false.
direct() { # version, file, output
  local L="$RUNNER_TEMP/lib-$1"; mkdir -p "$L"
  cp "$OUT/$1-1/capture/Captured.lean" "$OUT/$1-1/generated/Expected.lean" "$1/Spec.lean" "$L/"; cp "$2" "$L/Check.lean"
  ( cd "$L"; export LEAN_PATH="$TC/share/anneal/prebuilt/lib:$L"
    for f in Captured Spec Expected; do [ -f $f.olean ] || "$TC/lean/bin/lean" -o $f.olean $f.lean; done
    time timeout 1200 "$TC/lean/bin/lean" Check.lean ) > "$OUT/$3" 2>&1
  echo "==== $3"; head -c 6000 "$OUT/$3"
}
[ -f direct ] && direct fixed fixed/Proof.lean direct.txt
direct broken extra/BrokenPromise.lean extra-broken.txt
direct lazy extra/LazyPromise.lean extra-lazy.txt
rm -rf "$OUT"/*/anneal "$OUT"/*/lean-lib
exit 0
