#!/usr/bin/env bash
unset CI
export PATH="$HOME/.elan/bin:$PATH"
root=$PWD; out=$root/out; mkdir -p "$out"
T='/usr/bin/time -f "wall %e s, memory %M KB"'
for v in fixed broken; do
  echo "######## translate $v"
  mkdir -p "$out/$v"
  for n in 1 2 3; do
    echo "==== $v, translation, run $n"
    /usr/bin/time -f "charon: wall %e s, memory %M KB" aeneas-release/charon rustc --preset=aeneas --dest-file "$out/$v/bank.llbc" -- bank/rust/bank_$v.rs --crate-name=bank --crate-type=rlib --edition=2021
    /usr/bin/time -f "aeneas: wall %e s, memory %M KB" aeneas-release/aeneas -backend lean "$out/$v/bank.llbc" -dest "$out/$v" -no-progress-bar
  done
  ls -la "$out/$v"
  cat "$out/$v/Bank.lean"
done
rm -f *.rlib
cd bank/aeneas
for v in fixed broken; do
  cp "$out/$v/Bank.lean" Bank.lean
  lake build Bank 2>&1 | tail -20
  for f in tries/*.lean; do
    echo "######## $v: $f"
    /usr/bin/time -f "wall %e s, memory %M KB" lake lean "$f" 2>&1 | tee "$out/$v/$(basename "$f" .lean).log"
  done
done
exit 0
