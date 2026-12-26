#!/usr/bin/env bash
# Extra file only (the three timed runs of both versions are in the run before this one).
cd "$(dirname "$0")" || exit 1
OUT="$RUNNER_TEMP/out"; mkdir -p "$OUT"
TC=$(ls -d ~/.cache/anneal/toolchain/*/ | head -1)
cargo anneal verify --lean-memory-mb 12000 --request broken/request.json --artifacts "$OUT/broken-1" --export-lean-lib > "$OUT/broken-1.log" 2>&1
echo "==== extra, not part of Anneal's check: the promise is false for the broken bank"
( time LEAN_PATH="$TC/share/anneal/prebuilt/lib:$OUT/broken-1/lean-lib" timeout 900 "$TC/lean/bin/lean" extra/BrokenPromise.lean ) 2>&1 | tee "$OUT/extra.txt" | head -c 6000
rm -rf "$OUT"/*/anneal "$OUT"/*/lean-lib
exit 0
