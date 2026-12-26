#!/usr/bin/env bash
# Draft rounds: translate the three versions, then run every draft in tries/ against the correct one.
unset CI
export PATH="$HOME/.elan/bin:$PATH"
root=$PWD; out=$root/out; mkdir -p "$out"
run() { echo "\$ $*"; /usr/bin/time -f "wall %e s, memory %M KB" "$@"; echo "exit code $?"; }
echo "Machine: $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2 | xargs), $(nproc) cores"
for v in fixed broken lazy lazy2; do
  mkdir -p "$out/$v"
  {
    run aeneas-release/charon rustc --preset=aeneas --dest-file out/$v/qr.llbc -- qr/rust/qr_$v.rs --crate-name=qr --crate-type=rlib --edition=2021
    run aeneas-release/aeneas -backend lean out/$v/qr.llbc -dest out/$v -no-progress-bar
    cat out/$v/Qr.lean
  } 2>&1 | tee "$out/log_translate_$v.txt"
done
cd qr/aeneas
for v in ${TRY_ON:-fixed broken lazy lazy2}; do
  cp "$out/$v/Qr.lean" Qr.lean; run lake build Qr
  for f in tries/*.lean; do [ -e "$f" ] || continue; echo "######## $v: $f"; run timeout 200 lake lean "$f" 2>&1 | tee "$out/$v/$(basename "$f" .lean).log"; done
done
exit 0
