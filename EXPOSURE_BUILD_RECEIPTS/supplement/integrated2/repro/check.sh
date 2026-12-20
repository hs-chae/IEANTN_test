#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
test -f SHA256SUMS
temp=$(mktemp -d)
for f in manifest remote_check verify score projections contrast sensitivity gpu reproduce trace meter pathcheck tables originals header abundance cubes early predecessor crossing scalar_check small; do
 python3 -IB -OO "repro/$f.py"
done
for f in analytic baseline rank charge; do
  python3 -IB -OO "repro/$f.py" > "$temp/$f"
  v=$f
  if [ "$f" = analytic ];then v=reference;fi
  cmp "$temp/$f" "math/$v.json"
done
bash tools/primitive.sh > "$temp/bands"
cmp "$temp/bands" design/input/dyadic.txt
rm "$temp/bands" "$temp/analytic" "$temp/baseline" "$temp/rank" "$temp/charge"
rmdir "$temp"
printf '%s\n' 'All archived checks passed.'
