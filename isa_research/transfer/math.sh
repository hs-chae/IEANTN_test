#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source "${LCM_MATH_ENV:-/tmp/lcm-language-env}"
export TRANSFER_EXTRA_LEAN_PATH="${CONSUMER_OLEANS:-/tmp/isa-orch1-math}:$LEAN_PATH"
exec ./lean.sh "$@"
