#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?Supply compiled original models, bridge, and FP sources from the reviewed build}"
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
# Keep the underlying import hierarchy visible while overriding individual modules.
python3 - "$out" <<'PY'
import os
from pathlib import Path
import sys

out = Path(sys.argv[1])
for group in ("OriginalClosure", "LCMClosure"):
    directory = out / group
    directory.mkdir()
    for root in os.environ["LEAN_PATH"].split(os.pathsep):
        for source in (Path(root) / group).glob("*.olean"):
            target = directory / source.name
            if not target.exists():
                target.symlink_to(source.resolve())
PY
export LEAN_PATH="$out:$LEAN_PATH"
for module in OriginalClosure/BranchLookahead OriginalClosure/FFTNativeSuffix LCMClosure/StoreLog; do
  rm -f "$out/$module.olean"
  (cd ../.. && lean -s 65536 -o "$out/$module.olean" "$module.lean")
done
for audit in OriginalClosure/FFTAudit OriginalClosure/RoundingAudit LCMClosure/LogAudit; do
  (cd ../.. && lean -s 65536 "$audit.lean")
done
for module in ConditionalHistory Readback StoreValues; do
  lean -s 65536 -o "$out/$module.olean" "$module.lean"
done
(cd "$out" && leanchecker -v ConditionalHistory Readback StoreValues)
