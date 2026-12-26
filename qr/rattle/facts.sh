#!/usr/bin/env bash
# What was checked, what is counted, and a search for shortcuts.
set -uo pipefail
cd "$RATTLE_DIR/ours"
echo "-- the promise's file and the proof are the same in the four versions, apart from src/lib.rt:"
for v in broken lazy lazy_open; do diff -r fixed "$v" > /tmp/d.txt; echo "fixed / $v: $(grep -c '^diff' /tmp/d.txt) file(s) differ"; cat /tmp/d.txt; done
echo "-- sha256"; sha256sum fixed/*/* fixed/BUILD.bazel whole/*/* whole/BUILD.bazel
echo "-- shortcuts in our files (nothing should follow):"
grep -rnEi 'axiom|postulate|unproved|unsafe|assume|admit|sorry|proved *=|extern|foreign|\{!|(^|[ (])\?([ )]|$)' fixed whole || true
echo "-- axiom lists that Rattle wrote (nothing should follow):"
find "$RATTLE_DIR/bazel-bin/ours/fixed" "$RATTLE_DIR/bazel-bin/ours/whole" -name '*.axioms' -size +0 2>/dev/null
echo "-- lines that are not blank and not comments:"
for f in fixed/specs/Lib.antt fixed/proofs/Invariants.antt fixed/proofs/Lib.antt whole/proofs/Lib.antt whole/src/main.rt; do
  [ -f "$f" ] && echo "$(grep -vcE '^[[:space:]]*(--|//|$)' "$f") $f"
done
