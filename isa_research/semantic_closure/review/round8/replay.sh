#!/usr/bin/env bash
set -euo pipefail
: "${LEAN_PATH:?Supply pinned model, math, application and round-seven objects}"
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
modules=(CallerViews Syscalls ObserverChoice Portable)
for name in "${modules[@]}"; do
  lean -s 65536 -o "$out/$name.olean" "$name.lean"
done
(cd "$out" && leanchecker -v "${modules[@]}")
