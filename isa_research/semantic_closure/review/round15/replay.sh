#!/usr/bin/env bash
set -euo pipefail
: "${LEAN_PATH:?Supply the published scalar/vector/DUP objects and XML predecessors}"
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
mods=(Subnormal AllocatedDup OutputWidth)
for mod in "${mods[@]}"; do lean -j4 -s 65536 -o "$out/$mod.olean" "$here/$mod.lean"; done
(cd "$out" && leanchecker -v "${mods[@]}")
