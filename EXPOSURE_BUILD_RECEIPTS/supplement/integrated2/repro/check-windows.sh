set -euo pipefail
p=$(mktemp -d)
g++ -fopenmp -Wall -Wextra -std=c++17 -O3 repro/windows.cpp -o "$p/run"
OMP_NUM_THREADS=${OMP_NUM_THREADS:-12} "$p/run" > "$p/rows"
cmp "$p/rows" math/windows.dat
python3 -IB -OO repro/extremes.py "$p/rows" > "$p/answer"
cmp "$p/answer" math/extremes.json
echo "Finite event sweep and rational enclosures match."
rm "$p/run" "$p/rows" "$p/answer"
rmdir "$p"
p=$(mktemp -d)
g++ -Wall -Wextra -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined repro/small.cpp -o "$p/small"
"$p/small" >"$p/rows"
cmp "$p/rows" math/small.dat
python3 -IB -OO repro/small.py
rm "$p/rows" "$p/small"
rmdir "$p"
