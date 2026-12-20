#!/bin/bash
set -eu -o pipefail
cd "$(dirname "$0")"/..
d=$(mktemp -d)
python3 -IB -OO repro/low.py > "$d/lower.out"
cmp "$d/lower.out" study/lower.out
python3 -IB -OO repro/bincheck.py > "$d/bincheck.in"
cmp "$d/bincheck.in" study/bincheck.in
g++ -std=c++17 -O3 -march=native -fopenmp repro/cover.cpp -o "$d/count"
OMP_NUM_THREADS=${OMP_NUM_THREADS:-12} "$d/count" < "$d/bincheck.in" > "$d/bincheck.out"
cmp "$d/bincheck.out" study/bincheck.out
rm -- "$d"/{count,bincheck.in,bincheck.out,lower.out}
rmdir "$d"
echo 'Half-count finite check passed'
