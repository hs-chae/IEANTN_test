#!/bin/bash
set -eu
d=$(cd "$(dirname "$0")" && pwd)
k=$1; v=$2; shift 2
args=()
if [ "$v" != NL ]; then args+=(--network-input "$d/compute/network/$v"); fi
exec taskset -c 104-111 /usr/bin/python3 -I "$d/tools/isolated_compute.py" --work "$d/compute/work/$k" "${args[@]}" --timeout 1200 -- /bin/bash --noprofile --norc -c "$1"
