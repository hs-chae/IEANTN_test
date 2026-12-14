#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${ASL_FP_ENV:?Environment with the verified five application predecessors}"
bash verify.sh
out=$(realpath "$ASL_OUT")
source "$ASL_FP_ENV"
export LEAN_PATH="$out/objects:$ASL_SNAPSHOT:$ASL_PREDECESSOR:$ASL_PREDECESSOR/baseline/source:$LEAN_PATH"
export LD_LIBRARY_PATH="$ASL_Z3_LIB${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export PYTHONDONTWRITEBYTECODE=1
mkdir -p "$out/objects/EarlyReturn/Applications"
for mod in Unpack Folded Machines Results Audit; do
  lean -s 65536 -o "$out/objects/EarlyReturn/Applications/$mod.olean" "EarlyReturn/Applications/$mod.lean" >"$out/FP-$mod.log"
done
python3 native_applications.py "$ASL_LEGACY" "$ASL_PREDECESSOR/baseline/source/xml/shared_pseudocode.xml" "$out/native" >"$out/application_native.json"
cmp "$out/application_native.json" evidence/application_native.json
python3 application_inputs.py "$out" >"$out/application_inputs.json"
cmp "$out/application_inputs.json" evidence/application_inputs.json
cat "$out/FP-Audit.log"
