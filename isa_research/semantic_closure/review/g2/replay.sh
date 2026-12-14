#!/usr/bin/env bash
set -euo pipefail
: "${LEAN_PATH:?Provide the pinned source-machine and earlier PrimeCover proof objects}"
here=$(cd "$(dirname "$0")" && pwd)
source_root=$(cd "$here/../.." && pwd)
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT

# Lean resolves the LCMClosure namespace at the first matching search root.
# Reuse its pinned predecessor objects and rebuild every migrated direct client.
mkdir "$out/LCMClosure"
IFS=: read -ra roots <<< "$LEAN_PATH"
shopt -s nullglob
for root in "${roots[@]}"; do
  for object in "$root"/LCMClosure/*.olean; do
    file=${object##*/}
    case "$file" in DivisionConsumer.olean|DivisionTrace.olean|DivisionCover.olean|DivisionAudit.olean) continue;; esac
    [[ -e "$out/LCMClosure/$file" ]] || ln -s "$(realpath "$object")" "$out/LCMClosure/$file"
  done
done
export LEAN_PATH="$out:$LEAN_PATH"
production=()
for module in DivisionConsumer DivisionTrace DivisionCover DivisionAudit; do
  lean --root="$source_root" -j4 -s 65536 -o "$out/LCMClosure/$module.olean" "$source_root/LCMClosure/$module.lean"
  production+=("LCMClosure.$module")
done
modules=(G2Fetch G2Division G2Sites G2Application G2Controls G2Count G2Production G2Audit
  G2StoreMemory G2StoreSite G2Complete G2StoreControl G2StoreAudit)
if [[ ${G2_MAPPED:-0} == 1 ]]; then modules+=(G2MappedAudit); fi
for module in "${modules[@]}"; do
  lean --root="$here" -j4 -s 65536 -o "$out/$module.olean" "$here/$module.lean"
done
(cd "$out" && leanchecker -v "${production[@]}" "${modules[@]}")
python3 "$here/ledger.py"
if [[ -n ${ARM_XML_ARCHIVE:-} ]]; then python3 "$here/source.py" "$ARM_XML_ARCHIVE"; fi
