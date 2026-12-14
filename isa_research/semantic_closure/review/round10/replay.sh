#!/usr/bin/env bash
set -euo pipefail
: "${LEAN_PATH:?Supply pinned ASL page/return, original model, math, and rounds seven to nine}"
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
modules=(SourceReturn ReturnControl EveryByte ReturnAudit)
for name in "${modules[@]}"; do
  lean -s 65536 -o "$out/$name.olean" "$name.lean"
done
(cd "$out" && leanchecker -v "${modules[@]}")
