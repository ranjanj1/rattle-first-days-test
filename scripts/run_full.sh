#!/usr/bin/env bash
# run_full.sh LABEL FILE : follows rattle/README.md "Building without proofs" for one file, then runs it.
#   bazel build --output_groups=code //library/{core,os,access,heap,global,alloc,std}   (done once, by the workflow)
#   build/rattle build --unproved --crate-name NAME --output build/NAME --library-crates ... NAME=FILE,core,std
set -uo pipefail
label=${1:?label}; file=$(realpath "${2:?file}")
cd "${RATTLE_DIR:?RATTLE_DIR is not set}"
name=$(echo "$label" | tr -c 'a-zA-Z0-9\n' '_')
libs="core os access heap global alloc std"
args=()
for c in $libs; do args+=("$c=bazel-bin/library/$c/$c.rti"); done
build/rattle build --unproved --crate-name "$name" --output "build/$name" \
  --library-crates "${libs// /,}" "${args[@]}" "$name=$file,core,std" || { echo "build exit code: $?"; exit 3; }
echo "---- running build/$name"
"build/$name"; code=$?
echo "program exit code: $code"
exit 0
