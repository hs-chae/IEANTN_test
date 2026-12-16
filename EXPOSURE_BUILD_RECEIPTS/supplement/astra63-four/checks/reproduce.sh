#!/usr/bin/env bash
# Run in a disposable copy. Regenerate prime counts using little-endian byte order.
set -euo pipefail
cd "$(dirname "$0")"
test "$(python3 -IB -c 'import sys;print(sys.byteorder)')" = little
case "$#" in 0) which=all;; 1) which=$1;; *) exit 64;; esac
case "$which" in all|lcm|ray|local) ;; *) exit 64;; esac
export LC_ALL=C OMP_NUM_THREADS="${OMP_NUM_THREADS:-8}"
d=$(mktemp -d -t astra-math.XXXXXXXXXX)
cleanup(){
 case "$d" in */astra-math.??????????) if [[ -d "$d" && ! -L "$d" && -f "$d/.mine" ]];then rm -rf -- "$d";fi;;esac
}
trap cleanup EXIT
touch "$d/.mine"
cxx=("${CXX:-g++}" -Wall -Wextra -Werror -O3 -std=c++17 -march=native)
"${cxx[@]}" --version|head -1
python3 --version
confirm(){
 local expected=$1;shift
 "$@" > "$d/temp"
 cmp "$expected" "$d/temp"
 sha256sum "$expected"
}
if [ "$which" = all ] || [ "$which" = lcm ]; then
 confirm exhaust.json python3 -IB exhaust.py
 confirm seeds.txt python3 -IB seed.py
 for m in "" -O -OO;do
  confirm small.json python3 -IB $m checksmall.py
  confirm middle.json python3 -IB $m middle.py
  confirm large.txt python3 -IB $m large.py
 done
fi
if [ "$which" != lcm ];then
 "${cxx[@]}" prime.cpp -o "$d/count"
 for m in "" -O -OO;do
  confirm root.json python3 -IB $m root.py "$d/count"
  python3 -IB $m test_decimal.py
  confirm tail.json python3 -IB $m tail.py
 done
fi
if [ "$which" = all ] || [ "$which" = ray ]; then
 "${cxx[@]}" -fopenmp grid.cpp -o "$d/sieve"
 "${cxx[@]}" -fsanitize=undefined -fno-sanitize-recover=all floors.cpp -o "$d/check"
 mkdir "$d/grid"
 "$d/sieve" 0 120000 "$d/grid" > "$d/blocks"
 test "$(wc -l < "$d/blocks")" = 938
 (cd "$d/grid";sha256sum *.bin) > "$d/hashes"
 cmp grid-hashes.txt "$d/hashes"
 confirm full.txt "$d/check" "$d/grid" 120000
 confirm crossings.json python3 -IB crossings.py "$d/count" full.txt
fi
echo "Independent checks passed ($which)."

