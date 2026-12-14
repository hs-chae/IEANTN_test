#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?Supply frozen original-model, math, source-evaluator and transfer object roots}"
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
# Lean resolves a module group in a single object directory.
mkdir "$out/LCMClosure"
python3 - "$out/LCMClosure" <<'PY'
import os
import sys
from pathlib import Path
dest = Path(sys.argv[1])
for root in os.environ["LEAN_PATH"].split(os.pathsep):
    for src in (Path(root) / "LCMClosure").glob("*.olean"):
        if not (dest / src.name).exists():
            (dest / src.name).symlink_to(src.resolve())
PY
export LEAN_PATH="$out:$LEAN_PATH"
for name in UnsignedDivision DivisionDecoder DivisionMachine DivisionConsumer PrimeTrial DivisionTrace DivisionCover DivisionAudit; do
  rm -f "$out/LCMClosure/$name.olean"
  (cd ../.. && lean -s 65536 -o "$out/LCMClosure/$name.olean" "LCMClosure/$name.lean")
done
modules=(TrialCertificate TrialRun TrialReach UniqueTrace EventTrials GapCertificate TrialChecker Distinct ExtraStep RoundSixAudit)
for name in "${modules[@]}"; do
  lean -s 65536 -o "$out/$name.olean" "$name.lean"
done
(cd "$out" && leanchecker -v "${modules[@]}")
