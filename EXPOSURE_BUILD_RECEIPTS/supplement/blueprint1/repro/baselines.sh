#!/bin/bash
set -eu -o pipefail
cd "$(dirname "$0")"/..
mode=${1:-check}
case "$mode" in check|prepare) ;; *) exit 2;; esac
tmp=$(mktemp -d)
for pair in boundary:boundary.json edge:edge.json jump:jump.json divisor:divisor.jsonl; do
 python3 -IB -OO "repro/${pair%:*}.py" >"$tmp/${pair#*:}"
done
python3 -IB -OO repro/divisor.py 197 199 211 361 >"$tmp/more-divisors.jsonl"
python3 -IB -OO repro/divisor.py 367 373 >"$tmp/supplementary.jsonl"
for f in "$tmp"/*;do
 if test "$mode" = prepare && ! test -e "study/$(basename "$f")"; then cp "$f" study/;fi
 cmp "$f" "study/$(basename "$f")"
done
python3 -IB -OO repro/profile.py >"$tmp/profile.json"
if test "$mode" = prepare && ! test -e study/profile.json; then cp "$tmp/profile.json" study/;fi
cmp "$tmp/profile.json" study/profile.json
rm -f -- "$tmp"/{boundary.json,edge.json,jump.json,profile.json,divisor.jsonl,more-divisors.jsonl,supplementary.jsonl}
rmdir "$tmp"
echo "Finite comparison and endpoint probes checked."
