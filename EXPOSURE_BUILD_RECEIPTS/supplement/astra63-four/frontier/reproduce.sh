#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d -t astra-ranks.XXXXXXXX)
trap 'rm -f -- "$d/out"; rmdir "$d"' EXIT
for x in 361 367 373 379 383 389 397; do
 python3 -IB big.py "$x" > "$d/out"
 cmp "row-$x.json" "$d/out"
done
for flag in "" -O -OO; do
 for x in half wider check; do
  python3 -IB $flag "$x.py" > "$d/out"
  if [ "$x" = check ];then cmp frontier.json "$d/out";else cmp "$x.json" "$d/out";fi
 done
done
cat frontier.json
sha256sum *.json *.txt

