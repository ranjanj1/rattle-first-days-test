#!/usr/bin/env bash
# Fetches anthropics/rattle at one commit into $1 (shallow). No credentials are used.
set -euo pipefail
dest=${1:?destination folder}
sha=${RATTLE_SHA:?RATTLE_SHA is not set}
mkdir -p "$dest"
git init -q "$dest"
git -C "$dest" remote add origin https://github.com/anthropics/rattle.git
git -C "$dest" fetch -q --depth 1 origin "$sha"
git -C "$dest" checkout -q --detach FETCH_HEAD
echo "checked out: $(git -C "$dest" rev-parse HEAD)"
test "$(git -C "$dest" rev-parse HEAD)" = "$sha" || { echo "commit differs from the recorded one" >&2; exit 1; }
