#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${PUBLISHED_BUILD:?Fresh integrated Lean replay of b7402748}"
: "${ISA_BASE_REPLAY:?Pinned independent pre-closure replay}"
: "${ASL_PREDECESSOR:?Pinned ASL predecessor replay}"
: "${HINT_CHECKOUT:?Detached checkout of fa9c6ff5}"
: "${BRANCH_CHECKOUT:?Detached checkout of b7107d6c}"
: "${FFT_CHECKOUT:?Detached checkout of 3b25e592}"
[[ $(git -C "$BRANCH_CHECKOUT" rev-parse HEAD) == b7107d6cd78153c90cf61dc290c23761b9bd87ff ]]
python3 check.py "$HINT_CHECKOUT" "$FFT_CHECKOUT"
for tree in "$BRANCH_CHECKOUT" "$FFT_CHECKOUT" "$HINT_CHECKOUT"; do git -C "$tree" diff --quiet HEAD; done
source "$ISA_BASE_REPLAY/transfer-env"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.0-rc2
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
obj=("$PUBLISHED_BUILD"/fp/replay-*/objects)
[[ ${#obj[@]} == 1 ]]
mkdir -p "$out/OriginalClosure"
# The separately built mathematical roots occupy disjoint parts of the IEANTN
# namespace; Lean selects the first directory containing that top-level module.
python3 - "$out" "${obj[0]}" <<'PY'
from pathlib import Path
import os, sys
out = Path(sys.argv[1])
for base in [sys.argv[2], *os.environ["LEAN_PATH"].split(":")]:
    src = Path(base)/"IEANTN"
    for f in src.rglob("*"):
        if f.is_file():
            dest = out/"IEANTN"/f.relative_to(src)
            dest.parent.mkdir(parents=True, exist_ok=True)
            if not dest.exists():
                dest.symlink_to(f.resolve())
PY
export LEAN_PATH="$out:$PUBLISHED_BUILD:$PUBLISHED_BUILD/original-kernels/lean:${obj[0]}:$ISA_BASE_REPLAY/transfer:$ISA_BASE_REPLAY/consumer:$ISA_BASE_REPLAY/fresh/.lake/build/lib/lean:$ISA_BASE_REPLAY/fp/.lake/build/lib/lean:$ISA_BASE_REPLAY/fp-process:$ASL_PREDECESSOR:$ASL_PREDECESSOR/baseline/source:$LEAN_PATH"
(cd "$BRANCH_CHECKOUT/isa_research/semantic_closure/hol_bridge" && lean -o "$out/Branches.olean" Branches.lean)
lean -s 65536 BranchLoss.lean
lean -s 65536 Published.lean
for name in Logical BitMask Periodic HintCoverage; do
  (cd "$HINT_CHECKOUT/isa_research/semantic_closure" && lean -s 65536 -o "$out/OriginalClosure/$name.olean" "OriginalClosure/$name.lean")
done
(cd "$FFT_CHECKOUT/isa_research/semantic_closure" && lean -s 65536 -o "$out/OriginalClosure/FFTMask.olean" OriginalClosure/FFTMask.lean)
lean -s 65536 FFTW.lean
