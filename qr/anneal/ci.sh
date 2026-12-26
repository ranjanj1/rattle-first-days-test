#!/usr/bin/env bash
# Round 1: can Anneal read a loop, an array, bit shifts, and the QR code itself? The proofs are placeholders.
cd "$(dirname "$0")" || exit 1
OUT="$RUNNER_TEMP/out"; mkdir -p "$OUT"
cargo anneal --version
for v in loop array shift write_read back; do
  echo "==== $v"
  /usr/bin/time -v cargo anneal verify --request probe/$v/request.json --artifacts "$OUT/$v" 2>&1 | tee "$OUT/$v.log" | head -c 6000
done
TC=$(ls -d ~/.cache/anneal/toolchain/*/ | head -1)
find "$TC/share/anneal/prebuilt" -maxdepth 6 | sed "s#$TC##" | sort > "$OUT/tree.txt"
rm -rf "$OUT"/*/anneal "$OUT"/*/lean-lib
exit 0
