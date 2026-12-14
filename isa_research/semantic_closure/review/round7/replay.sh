#!/usr/bin/env bash
set -euo pipefail
: "${LEAN_PATH:?Supply the pinned source, math, model and round-six object roots}"
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
modules=(Grammar Authenticated PhysicalObservation Decoder Transcript WrongImage Receipt Visible)
for name in "${modules[@]}"; do
  lean -s 65536 -o "$out/$name.olean" "$name.lean"
done
lean -s 65536 -o "$out/RoundSevenAudit.olean" RoundSevenAudit.lean | tee "$out/ancestry.txt"
diff -u ancestry.txt "$out/ancestry.txt"
(cd "$out" && leanchecker -v "${modules[@]}" RoundSevenAudit)
