#!/usr/bin/env bash
# Times Rattle on our code. Before each run, only our own results are deleted, so all of our code and proof is
# checked again, and Rattle's own core library is not. No disk cache is used here.
set -uo pipefail
cd "$RATTLE_DIR"
fresh() { for n in "$@"; do chmod -R u+w "bazel-bin/ours/$n" 2>/dev/null; rm -rf "bazel-bin/ours/$n"; done; }
timed() {
  local name=$1; shift
  /usr/bin/time -f "$name: exit %x, %e seconds" "$@" 2>&1 | grep -E "^found|processes:|^$name:"
}
grep -m1 'model name' /proc/cpuinfo; echo "cores: $(nproc)"
for run in 1 2 3; do fresh fixed; timed "TIME fixed run $run" bazel build //ours/fixed:qr; done
for run in 1 2 3; do fresh broken; timed "TIME broken run $run" bazel build //ours/broken:qr; done
for run in 1 2 3; do fresh fixed whole; timed "TIME fixed and whole program run $run" bazel build //ours/whole; done
