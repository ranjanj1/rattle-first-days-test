#!/usr/bin/env bash
# Ask Anneal to check both versions, and keep what it wrote.
cd "$(dirname "$0")" || exit 1
OUT="$RUNNER_TEMP/out"; mkdir -p "$OUT"
find ~/.cache/anneal -maxdepth 6 | sort > "$OUT/tree.txt"
for v in fixed broken; do
  echo "==== $v"
  /usr/bin/time -v cargo anneal verify --request $v/request.json --artifacts "$OUT/$v" 2>&1 | tee "$OUT/$v.log"
done
exit 0
