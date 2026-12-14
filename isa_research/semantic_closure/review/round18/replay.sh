#!/usr/bin/env bash
set -euo pipefail
: "${LEAN_PATH:?Provide round 16/17 and the published source predecessor objects}"
dir=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
mods=(FiniteGrid FiniteRound RawSpecial RawReturn RawFinite RawCompatible RawMachine RawOrder NaNCount RawAccuracy RawInvalid RawPhysical RawControls RawInexact RawAudit RawExceptional)
for mod in "${mods[@]}"; do lean -j4 -s 65536 -o "$out/$mod.olean" "$dir/$mod.lean"; done
cd "$out"
leanchecker -v FiniteGrid FiniteRound RawSpecial RawReturn
leanchecker -v RawFinite RawCompatible RawMachine
leanchecker -v RawOrder NaNCount RawAccuracy RawInvalid
leanchecker -v RawPhysical RawControls
leanchecker -v RawInexact RawAudit
leanchecker -v RawExceptional
