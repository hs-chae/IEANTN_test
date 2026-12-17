set -euo pipefail
cd "$(dirname "$0")"
test ! -e witnesses
python3 -IB instrument.py
g++ -O3 dfs.cpp -o dfs
python3 -B L.py > pattern
python3 -B many.py > fails
python3 -B more.py > short
sha256sum witnesses
python3 -IB -OO lift.py witnesses "$1"
