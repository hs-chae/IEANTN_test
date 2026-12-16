#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C OMP_NUM_THREADS="${OMP_NUM_THREADS:-8}"
[[ $OMP_NUM_THREADS =~ ^([1-9]|[1-5][0-9]|6[0-4])$ ]] || exit 64
if (( $# ));then [[ $# == 1 && $1 =~ ^[1-9][0-9]{6,7}$ && $1 -ge 1593331 && $1 -le 10954131 ]] || exit 64;fi
d=$(mktemp -d -t astra-peaks.XXXXXXXXXX)
cleanup(){
 case "$d" in */astra-peaks.??????????) if [[ -d "$d" && ! -L "$d" && -f "$d/.mine" ]];then rm -rf -- "$d";fi;;esac
}
trap cleanup EXIT
touch "$d/.mine"
for exe in exact lower;do
 "${CXX:-g++}" -O3 -std=c++17 -Wall -Wextra -Werror -fopenmp -ftrapv "$exe.cpp" -o "$d/$exe"
done
for n in 739 743 751 757 761 769;do
 if [[ $# == 1 && $n -ne 739 ]];then
  limit=10954131
  case "$n" in 743) limit=2582366;; 751) limit=4294203;; 757) limit=7040359;; esac
  if (( $1 <= limit ));then "$d/exact" "$n" "$d/previous" "$1" > "$d/k$n";else "$d/exact" "$n" "$d/previous" > "$d/k$n";fi
  awk -v a="$n" -v r="$1" 'NR>1 && $1==r{print a,r,$2}' "$d/k$n"
 elif [[ $# == 0 ]];then "$d/exact" "$n" "$d/previous" > "$d/k$n"
 fi
done
if [[ $# == 1 ]];then exit 0;fi
export d
mkdir "$d/bestrows"
python3 -IB - <<'PY'
from pathlib import Path
last=772
for line in Path("trials.txt").read_text().splitlines():
 row=line.split()
 if len(row)!=9 or not all(v.isascii() and v.isdigit() for v in row[:2]):raise ValueError("block format")
 a,b=map(int,row[:2])
 if not last+1==a<=b<=19999:raise ValueError("nonconsecutive blocks")
 last=b
if last!=19999:raise ValueError("coverage")
PY
xargs -P "$OMP_NUM_THREADS" -n9 bash -ec '"$d/lower" "$@" > "$d/bestrows/$1"' sh < trials.txt
for mode in "" -O -OO;do
 python3 -IB $mode tail.py > "$d/tail"
 cmp "$d/tail" tail.json
 python3 -IB $mode check.py "$d" > "$d/check"
 cmp "$d/check" result.json
done
sha256sum result.json tail.json
