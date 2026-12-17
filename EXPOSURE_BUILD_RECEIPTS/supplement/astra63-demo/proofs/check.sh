#!/usr/bin/env bash
# Requires the pinned compiler and generic libraries already on LEAN_PATH.
set -euo pipefail
home=$(cd "$(dirname "$0")" && pwd)
input=$(realpath "$1")
work=$(realpath -m "$2")
mkdir "$work"
cd "$work"
cp "$home"/{Protected,StableTransfer}.lean .
python3 -IB "$home/adapt.py" "$input" StableBounds.lean
python3 -IB "$home/vary.py" "$input" VariableWitness.lean
for mod in StableTransfer Protected;do
  sol=DudekPlatt.v3
  [ "$mod" != Protected ] || sol=Lcm.v2
  python3 "$input/tools/prove.py" --root "$input" --root "$input/Solutions/$sol" --root "$work" --out "$work/$mod-build" "$mod"
  cat "$work/$mod-build/$mod.txt"
done
python3 -IB - <<'PY'
import json,pathlib
for name,expect in [('StableTransfer',['Stable.first','Stable.second']),('Protected',['LcmDev.Criterion.protected_transfer','LcmDev.Criterion.distinct_fillers'])]:
 p=pathlib.Path(name+'-build')
 info=json.load(open(p/'compiled.json'))
 if info['roots']!=[name] or any(row['admit_warning']for row in info['modules'].values()):raise ValueError('build')
 x=(p/(name+'.txt')).read_text().splitlines()
 for decl in expect:
  if x.count("'"+decl+"' depends on axioms: [propext, Classical.choice, Quot.sound]")!=1:raise ValueError(decl)
PY
sha256sum *.lean
