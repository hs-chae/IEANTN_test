#!/usr/bin/env bash
set -euo pipefail
: "${LEAN_PATH:?Supply the audited scalar, vector and round-15 objects}"
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
mods=(Lattice TinyRound TinyAdd TinyWords TinyStep TinyExamples TinyMixed TinyFlags TinyTotal TinyBoundary TinyAudit)
for mod in "${mods[@]}"; do lean -j4 -s 65536 -o "$out/$mod.olean" "$here/$mod.lean"; done
(cd "$out" && leanchecker -v "${mods[@]}")
