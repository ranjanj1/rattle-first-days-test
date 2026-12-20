#!/usr/bin/env bash
# run_case.sh LABEL MODE FILE
#   MODE mir  : build/rattle mir          (reads the file and lowers it to MIR; parser errors show here)
#   MODE full : build the standard library interfaces first (see run_full.sh) and run the program
# Prints the input, the exact command, the compiler's own output and the exit code.
# It never decides pass or fail: the output is the result. A summary line goes to the job summary.
set -uo pipefail
label=${1:?label}; mode=${2:?mode}; file=${3:?file}
RATTLE_DIR=${RATTLE_DIR:?RATTLE_DIR is not set (the rattle/ folder of the checkout)}
out=${CASE_OUT:-$PWD/case-out}; mkdir -p "$out"

echo "################ $label"
echo "---- input: $file"
if [ -n "${SHOW_BYTES:-}" ]; then cat -A "$file"; else cat "$file"; fi
echo "---- command"
case "$mode" in
  mir)
    cmd=("$RATTLE_DIR/build/rattle" mir --crate-name case --output "$out/$label.mir" "$file")
    printf '%q ' "${cmd[@]}"; echo
    echo "---- compiler output (stdout+stderr)"
    "${cmd[@]}" >"$out/$label.txt" 2>&1; code=$?
    ;;
  full)
    echo "scripts/run_full.sh $label $file"
    echo "---- output (stdout+stderr)"
    "$(dirname "$0")/run_full.sh" "$label" "$file" >"$out/$label.txt" 2>&1; code=$?
    ;;
  *) echo "unknown mode $mode"; exit 2 ;;
esac
cat "$out/$label.txt"
echo "---- exit code: $code"
first=$(grep -m1 -E 'error|warning|panic|overflow|[0-9]' "$out/$label.txt" | cut -c1-110 | tr '|' '/')
echo "| $label | $mode | $code | ${first:-(no output)} |" >> "${GITHUB_STEP_SUMMARY:-/dev/null}"
exit "$code"
