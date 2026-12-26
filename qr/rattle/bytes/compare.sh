#!/usr/bin/env bash
# Runs show.rs twice: with the original Rust (rustc) and with the code that Rattle checks (Rattle's compiler).
# Each `lib.rt` has its promise in it. This program is built without proofs, since it only prints bytes.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
rustc --version
for which in fixed broken; do
  cat "$here/../../core-rattle/qr_$which.rs" "$here/show.rs" > "$WORK/rust_$which.rs"
  rustc -O -o "$WORK/rust_$which" "$WORK/rust_$which.rs" && "$WORK/rust_$which" > "$WORK/rust_$which.txt"

  lib="$RATTLE_DIR/ours/bytes_$which/lib"
  app="$RATTLE_DIR/ours/bytes_$which/app"
  mkdir -p "$lib/src" "$lib/specs" "$app/src"
  cp "$here/../$which/src/lib.rt" "$lib/src/"
  cp "$here/../$which/specs/Lib.antt" "$lib/specs/"
  printf 'load("//bazel:rules.bzl", "rattle_library")\n\nrattle_library(name = "qr", proved = False)\n' > "$lib/BUILD.bazel"
  printf 'load("//bazel:rules.bzl", "rattle_binary")\n\nrattle_binary(name = "show", proved = False, deps = ["//library/std", "//ours/bytes_%s/lib:qr"])\n' "$which" > "$app/BUILD.bazel"
  { echo 'use qr::{read, write};'; cat "$here/show.rs"; } > "$app/src/main.rs"
  (cd "$RATTLE_DIR" && bazel build --verbose_failures "//ours/bytes_$which/app:show") && "$RATTLE_DIR/bazel-bin/ours/bytes_$which/app/show" > "$WORK/rattle_$which.txt"

  echo "==== $which: $(wc -l < "$WORK/rust_$which.txt") lines from Rust, $(wc -l < "$WORK/rattle_$which.txt") lines from Rattle"
  sha256sum "$WORK/rust_$which.txt" "$WORK/rattle_$which.txt"
  if cmp "$WORK/rust_$which.txt" "$WORK/rattle_$which.txt"; then echo "==== $which: same bytes"; else echo "==== $which: DIFFERENT"; fi
  echo "-- the five texts, as Rattle's program printed them:"
  head -n 5 "$WORK/rattle_$which.txt"
done
echo "-- the fixed and the broken code should differ:"
cmp "$WORK/rattle_fixed.txt" "$WORK/rattle_broken.txt" || true
diff "$WORK/rattle_fixed.txt" "$WORK/rattle_broken.txt" | grep -c "^<" || true
