set -euo pipefail
out=$(mktemp -d)
g++ -O3 -std=c++17 design/CHALLENGES/psi.cpp -o "$out/psi"
"$out/psi" > "$out/a"
/usr/bin/python3 -IB -OO design/CHALLENGES/independent.py > "$out/b"
cmp "$out/a" "$out/b"
cat "$out/a"
rm "$out"/{psi,a,b};rmdir "$out"
