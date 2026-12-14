#!/usr/bin/env bash
set -euo pipefail
: "${LEAN_PATH:?Supply a fixed proof dependency tree}"
asl=$(realpath "$1")
case "$2" in
  c1d55375|827b2a03|1374b1f9) pin=$2 ;;
  *) exit 2 ;;
esac
for module in StagePort Machine StagePages PageReturn; do
  (cd "$asl" && sha256sum "AslClosure/$module.olean")
done
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
export LEAN_PATH="$out:$asl:$LEAN_PATH"
lean -s 65536 "$here/../../round7/RoundSevenAudit.lean"
lean -s 65536 "$here/../../round9/WeightedAudit.lean"
for module in SourceReturn ReturnControl EveryByte ReturnAudit; do
  (cd "$here/../../round10" && lean -s 65536 -o "$out/$module.olean" "$module.lean")
done
if [[ $pin != c1d55375 ]]; then
  yes='[]'
  no='[`AslClosure.Ports.Tables.walk, `AslClosure.Ports.Tables.fetch]'
  if [[ $pin == 1374b1f9 ]]; then
    yes='[`AslClosure.Ports.Tables.walk, `AslClosure.Ports.Tables.fetch]'
    no='[]'
  fi
  python3 - "$out/WalkDependency.lean" "$yes" "$no" <<'PYCODE'
import sys
from pathlib import Path
path,yes,no = sys.argv[1:]
Path(path).write_text("""
import ReturnAudit
import AslClosure.TableWalk
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`AslClosure.Ports.Tables.walk, `AslClosure.Ports.Tables.fetch] do
    unless (← getEnv).contains name do throwError "unloaded table path {name}"
  for root in [`AslClosure.tick,`RoundEight.SourceReturn.historical,
               `RoundEight.SourceReturn.complete_memory] do
    ISAConsumer.Audit.requirePaths root """ + yes + " " + no + "\n")
PYCODE
  (cd "$out" && lean -s 65536 -o WalkDependency.olean WalkDependency.lean)
fi
(cd "$out" && leanchecker -v SourceReturn ReturnControl EveryByte ReturnAudit)
