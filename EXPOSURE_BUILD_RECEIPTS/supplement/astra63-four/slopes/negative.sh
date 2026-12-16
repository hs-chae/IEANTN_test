#!/bin/bash
# Negative control. Only the shorter finite interval was scanned here.
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C OMP_NUM_THREADS="${OMP_NUM_THREADS:-8}"
tmp=$(mktemp -d -t astra-short.XXXXXXXXXX)
cleanup(){
 case "$tmp" in */astra-short.??????????) if [[ -d "$tmp" && ! -L "$tmp" && -f "$tmp/.mine" ]];then rm -rf -- "$tmp";fi;;esac
}
trap cleanup EXIT
touch "$tmp/.mine"
mkdir "$tmp/grid"
g++ -O3 -march=native -Wall -Wextra -Werror -std=c++17 -fopenmp grid.cpp -o "$tmp/sieve"
"$tmp/sieve" 0 2048 "$tmp/grid" > "$tmp/pages"
sed 's/load(184320/load(2048/;s/t=184319/t=2047/' search.cpp > "$tmp/short.cpp"
g++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=all "$tmp/short.cpp" -o "$tmp/short"
"$tmp/short" "$tmp/grid" > "$tmp/candidates"
python3 -IB levels.py "$tmp/candidates" > "$tmp/short.json"
cmp "$tmp/short.json" short-scan.json
python3 -IB - <<'PY'
import sys,json
from pathlib import Path
sys.path.insert(0,'.')
from levels import point,T,need
x,a,b,n,*rs=map(int,Path('records.txt').read_text().splitlines()[-1].split())
need(x==783322832219 and point(a,b,x)[1]*1000<4139*T)
full=json.loads(Path('result.json').read_text())
pilot=json.loads(Path('short-scan.json').read_text())
need(sorted([j for j in full['cuts']if full['cuts'][j]!=pilot['cuts'][j]])==['400','410','414'])
print('Reproduced short scan and the later counterexample to extending it.')
PY
