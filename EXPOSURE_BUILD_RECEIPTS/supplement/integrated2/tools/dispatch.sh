set -euo pipefail
cd "$(dirname "$0")/.."
exec 9>control/dispatch.lock
flock -n 9
exec python3 -B tools/experiment.py
