#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -f "$d"/{blocks,a,b}; rmdir "$d"' EXIT
g++ -std=c++17 -O3 -Wall -Werror blocks.cpp -o "$d/blocks"
"$d/blocks" > "$d/a"
/usr/bin/python3 -IB -OO check.py > "$d/b"
cmp "$d/a" "$d/b"
cmp "$d/a" windows.csv
sha256sum windows.csv
