#!/usr/bin/env bash
# Finish a fresh 3fe3d3f6 replay which got as far as DeepMind.lean and
# stopped at the missing original Arm64.Trusted.Linux.Effects import.
set -euo pipefail
cd "$(dirname "$0")/.."
: "${DM_CHECKOUT:?Pinned google-deepmind checkout}"
: "${ISA_CLOSURE_OUT:?Partially rebuilt production modules}"
: "${ISA_BASE_REPLAY:?Pinned ISA predecessor}"
: "${ASL_PREDECESSOR:?Pinned ASL predecessor}"
: "${DM_REVIEW_OUT:?New directory for rebuilding original Linux dependencies}"
[[ $(git -C "$DM_CHECKOUT" rev-parse HEAD) == 72cffaefbd014bdc9dea1765251eb851cf02914a ]]
git -C "$DM_CHECKOUT" diff --quiet HEAD -- arm64-semantics
source "$ISA_BASE_REPLAY/transfer-env"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.0-rc2
original="$DM_CHECKOUT/arm64-semantics"
cache="$original/Arm64/.lake/build/lib/lean"
mkdir "$DM_REVIEW_OUT"
cp -as "$cache/Arm64" "$DM_REVIEW_OUT/Arm64"
export LEAN_PATH="$ISA_CLOSURE_OUT:$DM_REVIEW_OUT:$ISA_BASE_REPLAY/transfer:$ISA_BASE_REPLAY/consumer:$ISA_BASE_REPLAY/fresh/.lake/build/lib/lean:$ISA_BASE_REPLAY/fp/.lake/build/lib/lean:$ASL_PREDECESSOR:$ASL_PREDECESSOR/baseline/source:$LEAN_PATH"
for mod in Linux/State Linux/Program Syscalls/Include/Errno Pure/Bytes Syscalls/Include/Uapi Linux/Effects; do
  path="Arm64/Trusted/$mod"
  if ! test -e "$DM_REVIEW_OUT/$path.olean"; then
    mkdir -p "$DM_REVIEW_OUT/$(dirname "$path")"
    (cd "$original" && lean -s 65536 -o "$DM_REVIEW_OUT/$path.olean" "$path.lean")
    echo "rebuilt original $path"
  fi
done
(cd hol_bridge && lean -s 65536 -o "$ISA_CLOSURE_OUT/DeepMind.olean" DeepMind.lean)
modules=(LCMClosure.{Reference,Store,DecodeStore,Endpoint,Audit}
         SemanticFP.{Reference,Normalize,Round,Arithmetic,Compare,Domain,NuSteps}
         Calculus Tokens Terms Logic DeepMind AslClosure.{Source,DDIInputs,Operators,Published,Machine,Audit})
leanchecker -v "${modules[@]}"
echo "All 23 task-owned modules independently kernel-rechecked."
