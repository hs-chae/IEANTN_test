#!/usr/bin/env bash
set -euo pipefail
: "${LEAN_PATH:?Supply original HOL bridge, machine simulation, scoped ASL and round-seven objects}"
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
inputs=(ArchitecturalQuotient CheckedDivision DivisionTokens DivisionTerms PhysicalDivision DivisionHandoff)
mkdir -p "$out/LCMClosure"
IFS=: read -ra roots <<< "$LEAN_PATH"
for ((i=${#roots[@]}-1;i>=0;i--)); do
  if [[ -d "${roots[i]}/LCMClosure" ]]; then
    cp -aL "${roots[i]}/LCMClosure/." "$out/LCMClosure/"
  fi
done
for m in "${inputs[@]}"; do rm -f "$out/LCMClosure/$m.olean"; done
export LEAN_PATH="$out:$LEAN_PATH"
cd "$here/../.."
for m in "${inputs[@]}"; do
  lean -s 65536 -o "$out/LCMClosure/$m.olean" "LCMClosure/$m.lean"
done
cd "$here"
for m in DivisionReceipt DivisionQuadrants PrefilledTrials DivisionAudit; do
  lean -s 65536 -o "$out/$m.olean" "$m.lean"
done
cd "$out"
leanchecker -v "${inputs[@]/#/LCMClosure.}" DivisionReceipt DivisionQuadrants PrefilledTrials DivisionAudit
