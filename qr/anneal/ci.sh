#!/usr/bin/env bash
# Ask Anneal to check the proof for the correct code. Then ask Lean directly, because Anneal prints only some errors.
cd "$(dirname "$0")" || exit 1
OUT="$RUNNER_TEMP/out"; mkdir -p "$OUT"
cargo anneal --version
TC=$(ls -d ~/.cache/anneal/toolchain/*/ | head -1)
v=fixed
echo "==== $v"
/usr/bin/time -v cargo anneal verify --lean-memory-mb 12000 --request $v/request.json --artifacts "$OUT/$v" --receipt-out "$OUT/$v-receipt.json" > "$OUT/$v.log" 2>&1
head -c 5000 "$OUT/$v.log"
echo "==== Lean directly, all messages"
L="$RUNNER_TEMP/lib"; mkdir -p "$L"
export LEAN_PATH="$TC/share/anneal/prebuilt/lib:$L"
lean() { "$TC/lean/bin/lean" "$@"; }
cp "$OUT/$v/capture/Captured.lean" "$OUT/$v/generated/Expected.lean" $v/Spec.lean $v/Proof.lean "$L/"
( cd "$L"
  for f in Captured Spec Expected; do lean -o $f.olean $f.lean 2>&1 | head -40; done
  time timeout 2400 "$TC/lean/bin/lean" Proof.lean ) > "$OUT/direct.txt" 2>&1
head -c 20000 "$OUT/direct.txt"
rm -rf "$OUT"/*/anneal "$OUT"/*/lean-lib
exit 0
