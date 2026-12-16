#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C OMP_NUM_THREADS="${OMP_NUM_THREADS:-8}"
d=$(mktemp -d -t astra-records.XXXXXXXXXX)
cleanup(){
 case "$d" in */astra-records.??????????) if [[ -d "$d" && ! -L "$d" && -f "$d/.mine" ]];then rm -rf -- "$d";fi;;esac
}
trap cleanup EXIT
touch "$d/.mine"
"${CXX:-g++}" -Wall -Wextra -Werror -std=c++17 -O3 -fopenmp -ftrapv scan.cpp -o "$d/scan"
"$d/scan" > "$d/candidates"
for mode in "" -O -OO;do
 python3 -IB $mode refine.py "$d/candidates" > "$d/report"
 cmp "$d/report" result.json
 python3 -IB $mode refine.py "$d/candidates" --table > "$d/suffix"
 cmp "$d/suffix" records.txt
done
sha256sum result.json records.txt
