#!/usr/bin/env bash
set -euo pipefail
: "${LEAN_PATH:?Supply pinned original model, mathematical, and round-seven/eight object roots}"
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
modules=(PrimeWindows WeightedCover WeightedMinimum MinimumCover WeightedHistorical MonotoneCosts MachineComparison WeightedAudit)
for name in "${modules[@]}"; do
  lean -s 65536 -o "$out/$name.olean" "$name.lean"
done
(cd "$out" && leanchecker -v "${modules[@]}")
