#!/usr/bin/env bash
# Ask Anneal to check each version listed in VERSIONS, then show Lean's own full messages for the proof file.
cd "$(dirname "$0")" || exit 1
OUT="$RUNNER_TEMP/out"; mkdir -p "$OUT"
TC=$(ls -d ~/.cache/anneal/toolchain/*/ | head -1)
for v in $(cat VERSIONS); do
  echo "==== $v"
  /usr/bin/time -v cargo anneal verify --lean-memory-mb 12000 --request $v/request.json --artifacts "$OUT/$v" --export-lean-lib 2>&1 | tee "$OUT/$v.log"
  ( time LEAN_PATH="$TC/share/anneal/prebuilt/lib:$OUT/$v/lean-lib" timeout 900 "$TC/lean/bin/lean" "$v/Proof.lean" ) > "$OUT/lean-$v.txt" 2>&1
  tail -c 6000 "$OUT/lean-$v.txt"
done
rm -rf "$OUT"/*/anneal "$OUT"/*/lean-lib
exit 0
