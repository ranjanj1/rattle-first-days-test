#!/usr/bin/env bash
# Ask Anneal to check both versions, keep what it wrote, then run the lab files with the same Lean.
cd "$(dirname "$0")" || exit 1
OUT="$RUNNER_TEMP/out"; mkdir -p "$OUT"
TC=$(ls -d ~/.cache/anneal/toolchain/*/ | head -1)
find "$TC/share/anneal/prebuilt" -maxdepth 3 | sed "s#$TC##" | sort > "$OUT/tree.txt"
for v in fixed broken; do
  echo "==== $v"
  /usr/bin/time -v cargo anneal verify --request $v/request.json --artifacts "$OUT/$v" --export-lean-lib 2>&1 | tee "$OUT/$v.log"
  LIB="$TC/share/anneal/prebuilt/lib:$OUT/$v/lean-lib"
  for f in lab/*.lean; do
    b=$(basename "$f" .lean)
    echo "---- lab $b on $v"
    ( time LEAN_PATH="$LIB" timeout 900 "$TC/lean/bin/lean" -DmaxRecDepth=4000 "$f" ) > "$OUT/lab-$v-$b.txt" 2>&1
    tail -c 1500 "$OUT/lab-$v-$b.txt"
  done
done
rm -rf "$OUT"/*/anneal "$OUT"/*/lean-lib
exit 0
