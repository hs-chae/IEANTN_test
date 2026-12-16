#!/usr/bin/env bash
# Run from a fresh copy after checks/reproduce.sh lcm and frontier/reproduce.sh and large/reproduce.sh and extension/reproduce.sh.
set -euo pipefail
case "$#" in 0) csv=0;;1) test "$1" = --csv; csv=1;; *) exit 64;; esac
cd "$(dirname "$0")"
export LC_ALL=C
export JOBS="${JOBS:-4}"
[[ $JOBS =~ ^([1-9]|1[0-6])$ ]] || exit 64
d=$(mktemp -d -t astra-million.XXXXXXXXXX)
cleanup(){
 case "$d" in */astra-million.??????????) if [[ -d "$d" && ! -L "$d" && -f "$d/.mine" ]];then rm -rf -- "$d";fi;;esac
}
trap cleanup EXIT
touch "$d/.mine"
for t in exact lower;do
 "${CXX:-g++}" -O3 -Wall -Wextra -Werror -std=c++17 -ftrapv "$t.cpp" -o "$d/$t"
done
export d
printf '%s\n' 739 733 | xargs -P "$JOBS" -n 1 bash -c '"$d/exact" "$1" > "$d/out$1"' sh
for mode in "" -O -OO;do
 python3 -IB $mode tail.py > "$d/tail"
 cmp "$d/tail" tail.json
 python3 -IB $mode rebuild.py "$d" > "$d/check"
 cmp "$d/check" result.json
done
if [ "$csv" = 1 ];then
 python3 -IB rebuild.py "$d" --csv > "$d/table"
 python3 -IB - "$d/table" <<'PY'
from pathlib import Path
import sys,hashlib,json
a=Path(sys.argv[1]).read_bytes()
if hashlib.sha256(a).hexdigest()!=json.load(open('result.json'))['body_sha'] or a.count(b'\n')!=1056366:raise ArithmeticError('table')
PY
 echo r,q733,q739
 cat "$d/table"
fi
sha256sum result.json tail.json >&2
