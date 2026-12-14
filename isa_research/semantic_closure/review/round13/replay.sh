#!/usr/bin/env bash
set -euo pipefail
: "${LEAN_PATH:?Supply the scalar XML and module objects and audited FP/ASL predecessors}"
: "${ARM_XML_ARCHIVE:?Supply the pinned architectural instruction XML archive}"
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
mkdir -p "$out/OriginalClosure"
IFS=: read -ra roots <<< "$LEAN_PATH"
for ((i=${#roots[@]}-1;i>=0;i--)); do
  if [[ -d "${roots[i]}/OriginalClosure" ]]; then
    cp -aL "${roots[i]}/OriginalClosure/." "$out/OriginalClosure/"
  fi
done
base=(FPControlDecode FPControlWords FPCompareEffect FPSelectCondition FPControlOperands
  FPControlExecute FPControlFetch FPControlApplication FPControlExamples FPControlAudit)
review=(RawControl CompleteDecode RawInventory Admission ReturnedControl SharpThreshold ControlAudit)
for m in "${base[@]}"; do rm -f "$out/OriginalClosure/$m.olean"; done
cd "$here/../.."
python3 fp_control_source.py "$ARM_XML_ARCHIVE" "$out/ControlXML.lean"
export LEAN_PATH="$out:$LEAN_PATH"
(cd "$out" && lean -s 65536 -o ControlXML.olean ControlXML.lean)
for m in "${base[@]}"; do lean -s 65536 -o "$out/OriginalClosure/$m.olean" "OriginalClosure/$m.lean"; done
cd "$here"
for m in "${review[@]}"; do lean -s 65536 -o "$out/$m.olean" "$m.lean"; done
cd "$out"
leanchecker -v ControlXML "${base[@]/#/OriginalClosure.}" "${review[@]}"
