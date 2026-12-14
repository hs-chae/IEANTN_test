#!/usr/bin/env bash
set -euo pipefail
: "${LEAN_PATH:?Supply scoped ASL, original model, round ten, and physical store objects}"
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
modules=(Prefilled PhysicalWrites EveryPrefix IssueAudit)
for name in "${modules[@]}"; do
  lean -s 65536 -o "$out/$name.olean" "$name.lean"
done
(cd "$out" && leanchecker -v "${modules[@]}")
