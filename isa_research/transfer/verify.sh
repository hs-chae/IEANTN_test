#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.0-rc2
export TRANSFER_OUT="${TRANSFER_OUT:-$(mktemp -d /tmp/isa-transfer-verify.XXXXXXXX)}"
lean --version
git -C "${DM_ROOT:-/tmp/lcm-isa-upstream-1212/arm64-semantics}" rev-parse HEAD
for mod in Projection Memory Words Fetch Exec Path Mapping Application; do
  echo "checking Transfer.$mod"
  ./lean.sh "Transfer/$mod"
done
./math.sh Transfer/Mathematics
./math.sh Transfer/Audit
./math.sh --checker Transfer ProofLib.BV.Flags
