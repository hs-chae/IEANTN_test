#!/usr/bin/env bash
set -euo pipefail
: "${LEAN_PATH:?Supply the audited original machine, round 6/7, scalar, FP and round 13 objects}"
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
mods=(Measured Scheduled MeasuredRoute OriginalSchedule Accounting RowPartition TotalLength
  Mutation Codec Census ExactReturn Lossless GuardReadback Audit14 PublicFPBoundary)
for m in "${mods[@]}"; do
  lean -j8 -s 65536 -o "$out/$m.olean" "$here/$m.lean"
done
(cd "$out" && leanchecker -v "${mods[@]}")
