set -euo pipefail
cd "$(dirname "$0")"
for arg in '' '--extra'; do
 python3 -IB capture.py $arg | python3 -IB - | python3 -IB -OO check.py $arg
done
