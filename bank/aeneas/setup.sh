#!/usr/bin/env bash
# Everything that is needed once: the released Aeneas + Charon, the Rust nightly Charon uses, Lean, mathlib.
set -eo pipefail
unset CI   # the release was built with CI unset (see lakefile.lean of the Aeneas library); keep it so nothing is rebuilt
root=$PWD
if [ ! -x aeneas-release/aeneas ]; then
  mkdir -p aeneas-release
  curl -fsSL "https://github.com/AeneasVerif/aeneas/releases/download/$AENEAS_RELEASE/aeneas-linux-x86_64.tar.gz" | tar xz -C aeneas-release
fi
ls aeneas-release; aeneas-release/aeneas -version; aeneas-release/charon version
rustup toolchain list | grep -q "$RUST_NIGHTLY" || rustup toolchain install "$RUST_NIGHTLY" --profile minimal -c rustc-dev,llvm-tools,rust-src,miri
if [ ! -x ~/.elan/bin/elan ]; then
  curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
fi
export PATH="$HOME/.elan/bin:$PATH"
cp aeneas-release/backends/lean/lean-toolchain bank/aeneas/lean-toolchain
cd bank/aeneas
if [ ! -f lake-manifest.json ]; then
  time MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
  time lake exe cache get
fi
grep -A3 '"url": "https://github.com/leanprover-community/mathlib4' lake-manifest.json; lean --version
time lake build aeneas/Aeneas 2>&1 | tail -5
df -h / | tail -1
