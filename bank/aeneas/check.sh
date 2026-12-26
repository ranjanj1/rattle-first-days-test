#!/usr/bin/env bash
# Translate both banks with Aeneas, then let Lean check the same promise and proof against each. 3 runs each.
unset CI
export PATH="$HOME/.elan/bin:$PATH"
root=$PWD; out=$root/out; mkdir -p "$out"
run() { echo "\$ $*"; /usr/bin/time -f "wall %e s, memory %M KB" "$@"; echo "exit code $?"; }
for v in fixed broken; do
  mkdir -p "$out/$v"
  {
    echo "Machine: $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2 | xargs), $(nproc) cores"
    aeneas-release/aeneas -version; echo "charon $(aeneas-release/charon version)"; (cd bank/aeneas && lean --version)
    for n in 1 2 3; do
      echo; echo "==== $v bank, translation, run $n"
      run aeneas-release/charon rustc --preset=aeneas --dest-file out/$v/bank.llbc -- bank/rust/bank_$v.rs --crate-name=bank --crate-type=rlib --edition=2021
      run aeneas-release/aeneas -backend lean out/$v/bank.llbc -dest out/$v -no-progress-bar
    done
    diff out/$v/Bank.lean bank/aeneas/generated/$v/Bank.lean && echo "out/$v/Bank.lean is the same as bank/aeneas/generated/$v/Bank.lean"
    cd bank/aeneas
    cp "$out/$v/Bank.lean" Bank.lean
    echo; echo "==== $v bank, Lean compiles the generated file"
    run lake build Bank
    for n in 1 2 3; do
      echo; echo "==== $v bank, Lean checks the promise and the proof (BankProof.lean), run $n"
      run lake lean BankProof.lean
    done
    echo; echo "==== for comparison: a file with only 'import Bank' in it"
    for n in 1 2 3; do run lake lean OnlyImports.lean; done
    if [ $v = broken ]; then
      echo; echo "==== separate: Lean proves that the promise is false for the broken bank (BrokenIsBroken.lean)"
      run lake lean BrokenIsBroken.lean
    else
      echo; echo "==== separate: what the notation of the promise means (WhatThePromiseSays.lean)"
      run lake lean WhatThePromiseSays.lean
    fi
    cd "$root"
  } 2>&1 | tee "$out/log_$v.txt"
done
if ls bank/aeneas/tries/*.lean >/dev/null 2>&1; then
  cd bank/aeneas
  for v in fixed broken; do
    cp "$out/$v/Bank.lean" Bank.lean; lake build Bank >/dev/null 2>&1
    for f in tries/*.lean; do echo "######## $v: $f"; run lake lean "$f" 2>&1 | tee "$out/$v/$(basename "$f" .lean).log"; done
  done
fi
exit 0
