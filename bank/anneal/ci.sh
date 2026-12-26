#!/usr/bin/env bash
# Ask Anneal to check the correct bank and the broken bank, three times each. Its own messages are the result.
cd "$(dirname "$0")" || exit 1
OUT="$RUNNER_TEMP/out"; mkdir -p "$OUT"
TC=$(ls -d ~/.cache/anneal/toolchain/*/ | head -1)
cargo anneal --version
for i in 1 2 3; do
  for v in fixed broken; do
    echo "==== $v, run $i"
    /usr/bin/time -v cargo anneal verify --lean-memory-mb 12000 --request $v/request.json \
      --artifacts "$OUT/$v-$i" --receipt-out "$OUT/$v-$i-receipt.json" --export-lean-lib 2>&1 | tee "$OUT/$v-$i.log"
  done
done
echo "==== the accepted proof, unchanged, on the broken bank"
/usr/bin/time -v cargo anneal verify --lean-memory-mb 12000 --request broken_old_proof/request.json --artifacts "$OUT/old" 2>&1 | head -c 60000 > "$OUT/old.log"
head -c 3000 "$OUT/old.log"
echo "==== extra, not part of Anneal's check: the promise is false for the broken bank"
( time LEAN_PATH="$TC/share/anneal/prebuilt/lib:$OUT/broken-1/lean-lib" timeout 900 "$TC/lean/bin/lean" extra/BrokenPromise.lean ) 2>&1 | tee "$OUT/extra.txt" | head -c 6000
rm -rf "$OUT"/*/anneal "$OUT"/*/lean-lib
exit 0
