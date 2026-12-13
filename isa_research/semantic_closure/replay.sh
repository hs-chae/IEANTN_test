#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${ISA_BASE_REPLAY:?Set to the previous independent ISA replay directory}"
: "${ASL_PREDECESSOR:?Set to the prior ASL language replay directory}"
: "${ASL_LEGACY:?Set to the historical ASLi source checkout}"
: "${ASL_HERD:?Set to the herdtools7 source checkout}"
: "${ARM_XML_ARCHIVE:?Set to the December 2019 Arm archive}"
: "${ISA_CLOSURE_OUT:?Select a new directory for this run}"
out=$(realpath -m "$ISA_CLOSURE_OUT")
mkdir "$out"
export ASL_OUT="$out" ASL_MATH_ENV="$ISA_BASE_REPLAY/transfer-env"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.0-rc2
python3 dependencies.py "$ARM_XML_ARCHIVE"
python3 fp/source.py "$ARM_XML_ARCHIVE"
bash asl/verify.sh > "$out/asl.log" 2>&1 || { tail -40 "$out/asl.log"; exit 1; }
source "$ASL_MATH_ENV"
export LEAN_PATH="$out:$ISA_BASE_REPLAY/transfer:$ISA_BASE_REPLAY/consumer:$ISA_BASE_REPLAY/fresh/.lake/build/lib/lean:$ISA_BASE_REPLAY/fp/.lake/build/lib/lean:$ASL_PREDECESSOR:$ASL_PREDECESSOR/baseline/source:$LEAN_PATH"
modules=()
compile() {
  local src=$1 module=$2
  local file=${module//./\/}
  mkdir -p "$out/$(dirname "$file")"
  (cd "$src" && lean -s 65536 -o "$out/$file.olean" "$file.lean") > "$out/$module.log" 2>&1 ||
    { tail -40 "$out/$module.log"; exit 1; }
  modules+=("$module")
}
for m in Reference Store DecodeStore Endpoint Audit; do compile . "LCMClosure.$m"; done
for m in Reference Normalize Round Arithmetic Compare Domain NuSteps; do compile fp "SemanticFP.$m"; done
for m in Calculus Tokens Terms Logic DeepMind; do compile hol_bridge "$m"; done
leanchecker -v "${modules[@]}" AslClosure.Source AslClosure.DDIInputs AslClosure.Operators AslClosure.Published AslClosure.Machine AslClosure.Audit
printf '%s\n' "${modules[@]}" > "$out/rebuilt-modules.txt"
