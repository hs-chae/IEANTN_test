#!/usr/bin/env bash
set -euo pipefail
: "${LEAN_PATH:?Provide the pinned source-machine and earlier PrimeCover proof objects}"
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
modules=(G2Fetch G2Division G2Sites G2Application G2Controls G2Count G2Production G2Audit)
if [[ ${G2_MAPPED:-0} == 1 ]]; then modules+=(G2MappedAudit); fi
for module in "${modules[@]}"; do
  lean -j4 -s 65536 -o "$out/$module.olean" "$here/$module.lean"
done
(cd "$out" && leanchecker -v "${modules[@]}")
python3 "$here/ledger.py"
