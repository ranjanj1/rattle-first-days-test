#!/usr/bin/env bash
# Translate the three versions with Aeneas, then let Lean check the same promise and proof against each. 3 runs each.
unset CI
export PATH="$HOME/.elan/bin:$PATH"
root=$PWD; out=$root/out; mkdir -p "$out"
run() { echo "\$ $*"; /usr/bin/time -f "wall %e s, memory %M KB" "$@"; echo "exit code $?"; }
for v in fixed broken lazy; do
  mkdir -p "$out/$v"
  {
    echo "Machine: $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2 | xargs), $(nproc) cores"
    aeneas-release/aeneas -version; echo "charon $(aeneas-release/charon version)"; (cd qr/aeneas && lean --version)
    echo; echo "==== $v version, plain Rust, the five texts"
    (cd qr/rust && QR=qr_$v.rs rustc --edition 2021 -o "$out/$v/show" show.rs && "$out/$v/show")
    for n in 1 2 3; do
      echo; echo "==== $v version, translation, run $n"
      run aeneas-release/charon rustc --preset=aeneas --dest-file out/$v/qr.llbc -- qr/rust/qr_$v.rs --crate-name=qr --crate-type=rlib --edition=2021
      run aeneas-release/aeneas -backend lean out/$v/qr.llbc -dest out/$v -no-progress-bar
    done
    echo "lines in the generated file: $(wc -l < out/$v/Qr.lean); holes in it (sorry, axiom, opaque): $(grep -cE '\b(sorry|axiom|opaque)\b' out/$v/Qr.lean)"
    cd qr/aeneas
    cp "$out/$v/Qr.lean" Qr.lean
    echo; echo "==== $v version, Lean compiles the generated file"
    run lake build Qr
    for n in 1 2 3; do
      echo; echo "==== $v version, Lean checks the promise and the proof (QrProof.lean), run $n"
      run lake lean QrProof.lean
    done
    echo; echo "==== for comparison: a file with only 'import Qr' in it"
    for n in 1 2 3; do run lake lean OnlyImports.lean; done
    case $v in
      fixed)  echo; echo "==== separate: what the notation of the promise means"; run lake lean WhatThePromiseSays.lean;;
      broken) echo; echo "==== separate: Lean proves that the promise is false for the broken version"; run lake lean BrokenIsBroken.lean;;
      lazy)   echo; echo "==== separate: Lean proves that the promise is false for the lazy version"; run lake lean LazyIsLazy.lean;;
    esac
    for f in tries/*.lean; do [ -e "$f" ] || continue; echo "######## $v: $f"; run timeout 200 lake lean "$f" 2>&1 | tee "$out/$v/$(basename "$f" .lean).log"; done
    cd "$root"
  } 2>&1 | tee "$out/log_$v.txt"
done
exit 0
