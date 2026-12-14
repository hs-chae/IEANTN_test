#!/usr/bin/env bash
set -euo pipefail
: "${LEAN_PATH:?Supply the audited round-16 objects and original source modules}"
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
mods=(OverflowRules OverflowRound OverflowAdd OverflowStep OverflowMixed OverflowExamples OverflowMutation OverflowObserve OverflowPhysical OverflowTie OverflowAudit)
for mod in "${mods[@]}"; do lean -j4 -s 65536 -o "$out/$mod.olean" "$here/$mod.lean"; done
cd "$out"
leanchecker -v OverflowRules OverflowRound OverflowAdd OverflowStep OverflowMixed OverflowExamples
leanchecker -v OverflowObserve OverflowTie
leanchecker -v OverflowMutation OverflowPhysical OverflowAudit
