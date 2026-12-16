#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C OMP_NUM_THREADS="${OMP_NUM_THREADS:-12}"
test "$(python3 -IB -c 'import sys;print(sys.byteorder)')" = little
d=$(mktemp -d -t astra-slopes.XXXXXXXXXX)
cleanup(){
 case "$d" in */astra-slopes.??????????) if [[ -d "$d" && ! -L "$d" && -f "$d/.mine" ]];then rm -rf -- "$d";fi;;esac
}
trap cleanup EXIT
touch "$d/.mine"
"${CXX:-g++}" -Wall -Wextra -Werror -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=all search.cpp -o "$d/search"
if (( $# == 0 ));then
 "${CXX:-g++}" -Wall -Wextra -Werror -O3 -std=c++17 -march=native -fopenmp grid.cpp -o "$d/gridgen"
 g="$d/grid";mkdir "$g"
 "$d/gridgen" 0 184320 "$g" > "$d/blocks"
 test "$(wc -l < "$d/blocks")" = 1440
elif [[ $# == 2 && $1 == --grid ]];then g=$(realpath -e -- "$2");else exit 64;fi
(cd "$g"; sha256sum *.bin) > "$d/grid-hashes"
cmp grid-hashes.txt "$d/grid-hashes"
"$d/search" "$g" > "$d/candidates"
for mode in "" -O -OO;do
 python3 -IB $mode levels.py "$d/candidates" > "$d/res"
 cmp "$d/res" result.json
 python3 -IB $mode levels.py "$d/candidates" --table > "$d/records"
 cmp "$d/records" records.txt
done
sha256sum grid-hashes.txt result.json records.txt
