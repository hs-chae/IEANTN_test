#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${ASL_FP_ENV:?Environment with the verified five application predecessors}"
bash verify.sh
source "$ASL_FP_ENV"
bash verify_applications.sh
