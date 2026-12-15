#!/bin/bash
set -eu
export LEAN_NUM_THREADS=6
fail=0
go(){
 local k="$1";shift
 echo REBUILD "$k" "$@"
 (cd "Solutions/$k" && lake build "$@") || { echo "FAILED $k"; fail=1; }
}
go Lcm.v1
go Lcm.v2
go QRHPropagation.v1 PropagationSolution MaximumReplay
go QRHPropagation.v2 Phase2Solution Phase2Replay ComparisonsPhase2
go DudekPlattNumerics.v5
go DudekPlattNumerics.v6
go Table4Evolution.v1
exit "$fail"
