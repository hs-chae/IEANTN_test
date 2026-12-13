#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${ISA_CLOSURE_OUT:?Use the replay output of the reviewed commit}"
: "${ISA_BASE_REPLAY:?Use the pinned independent ISA replay}"
: "${ASL_PREDECESSOR:?Use the pinned ASL predecessor replay}"
: "${ARM_XML_ARCHIVE:?Use the December 2019 archive}"
source "$ISA_BASE_REPLAY/transfer-env"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.0-rc2
export LEAN_PATH="$ISA_CLOSURE_OUT:$ISA_BASE_REPLAY/transfer:$ISA_BASE_REPLAY/consumer:$ISA_BASE_REPLAY/fresh/.lake/build/lib/lean:$ISA_BASE_REPLAY/fp/.lake/build/lib/lean:$ASL_PREDECESSOR:$ASL_PREDECESSOR/baseline/source:$LEAN_PATH"
python3 check.py "$ARM_XML_ARCHIVE"
lean -s 65536 Controls.lean
