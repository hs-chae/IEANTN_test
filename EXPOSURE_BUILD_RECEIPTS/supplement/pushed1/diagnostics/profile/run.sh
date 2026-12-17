set -euo pipefail
cd "$(dirname "$0")"
g++ -O3 dfs.cpp -o dfs
python3 L.py
python3 small.py > out
python3 exact.py $(python3 -c 'from L import *;print(*sorted(n for n in J.union(P) if n<212))') > result
python3 many.py > fails
python3 more.py > short
wc -l out result fails short
sha256sum out result fails short
cat short
