#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?Supply original-kernel and mathematical dependency paths for the integrated replay}"
: "${FP_OBJECTS:?Supply the rebuilt SemanticFP object root}"
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
mkdir -p "$out/SemanticFP"
for file in "$FP_OBJECTS"/SemanticFP/*.olean; do ln -s "$file" "$out/SemanticFP/"; done
export LEAN_PATH="$out:$LEAN_PATH"
# Rebuild the numerical transition and consumer from the reviewed checkpoint.
# The newer helper-only rounding check below uses the separate candidate object.
for name in NuSteps FFTSteps Applications Stops NuError FFTError; do
  rm "$out/SemanticFP/$name.olean"
  (cd ../../fp && lean -s 65536 -o "$out/SemanticFP/$name.olean" "SemanticFP/$name.lean")
done
for m in PrimePath RetTrace MemoryRow FFTBoundary; do
  lean -s 65536 -o "$out/$m.olean" "$m.lean"
done
(cd ../.. && lean -s 65536 LCMClosure/StoredCover.lean && lean -s 65536 OriginalClosure/FFTAudit.lean)
(cd "$out" && leanchecker -v PrimePath RetTrace MemoryRow FFTBoundary)
if [[ -n "${CANDIDATE_FP:-}" ]]; then
  LEAN_PATH="$CANDIDATE_FP:$LEAN_PATH" lean -s 65536 -o "$out/Rounding.olean" Rounding.lean
fi
