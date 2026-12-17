#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"/..
python3 -IB -OO diagnostics/profile/tail.py
gzip -dc diagnostics/profile/witnesses.gz | python3 -IB -OO diagnostics/profile/lift.py /dev/stdin study/more-divisors.jsonl
