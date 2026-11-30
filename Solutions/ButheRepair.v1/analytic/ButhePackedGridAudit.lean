/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButhePackedGrid000
import ButhePackedGrid001
import ButhePackedGrid002
import ButhePackedGrid003
import ButhePackedGrid004
import ButhePackedGrid005
import ButhePackedGrid006
import ButhePackedGrid007
import ButhePackedGrid008
import ButhePackedGrid009
import ButhePackedGrid010
import ButhePackedGrid011
import ButhePackedGrid012
import ButhePackedGrid013
import ButhePackedGrid014
import ButhePackedGrid015
import ButhePackedGrid016
import ButhePackedGrid017
import ButhePackedGrid018
import ButhePackedGrid019
import ButhePackedGrid020
import ButhePackedGrid021
import ButhePackedGrid022
import ButhePackedGrid023
import ButhePackedGrid024
import ButhePackedGrid025
import ButhePackedGrid026
import ButhePackedGrid027
import ButhePackedGrid028
import ButhePackedGrid029
import ButhePackedGrid030
import ButhePackedGrid031
import ButhePackedGrid032
import ButhePackedGrid033
import ButhePackedGrid034
import ButhePackedGrid035
import ButhePackedGrid036
import ButhePackedGrid037
import ButhePackedGrid038
import ButhePackedGrid039
import ButhePackedGrid040
import ButhePackedGrid041
import ButhePackedGrid042
import ButhePackedGrid043
import ButhePackedGrid044
import ButhePackedGrid045
import ButhePackedGrid046
import ButhePackedGrid047
import ButhePackedGrid048
import ButhePackedGrid049
import ButhePackedGrid050
import ButhePackedGrid051
import ButhePackedGrid052
import ButhePackedGrid053
import ButhePackedGrid054
import ButhePackedGrid055
import ButhePackedGrid056
import ButhePackedGrid057
import ButhePackedGrid058
import ButhePackedGrid059
import ButhePackedGrid060
import ButhePackedGrid061
import ButhePackedGrid062
import ButhePackedGrid063
import ButhePackedGrid064
import ButhePackedGrid065
import ButhePackedGrid066
import ButhePackedGrid067
import ButhePackedGrid068
import ButhePackedGrid069
import ButhePackedGrid070
import ButhePackedGrid071
import ButhePackedGrid072
import ButhePackedGrid073
import ButhePackedGrid074
import ButhePackedGrid075
import ButhePackedGrid076
import ButhePackedGrid077
import ButhePackedGrid078
import ButhePackedGrid079
import ButhePackedGrid080
import ButhePackedGrid081
import ButhePackedGrid082
import ButhePackedGrid083
import ButhePackedGrid084
import ButhePackedGrid085
import ButhePackedGrid086
import ButhePackedGrid087
import ButhePackedGrid088
import ButhePackedGrid089
import ButhePackedGrid090
import ButhePackedGrid091
import ButhePackedGrid092
import ButhePackedGrid093
import ButhePackedGrid094
import ButhePackedGrid095
import ButhePackedGrid096
import ButhePackedGrid097
import ButhePackedGrid098
import ButhePackedGrid099
import ButhePackedGrid100
import ButhePackedGrid101
import ButhePackedGrid102
import ButhePackedGrid103
import ButhePackedGrid104

import ButhePackedMomentDecode
import Lean

/-! This module checks the types and axiom closures of all imported numerical
facts. It is an audit, not a substitute for their kernel-checked proofs and not
by itself a claim of source-first C program verification. -/
set_option maxHeartbeats 0
open Lean Elab Command

private def packedFactName (index : Nat) : Name :=
  let digits := toString index
  let padding := String.ofList (List.replicate (5 - digits.length) '0')
  Name.str `ButheRepair.PackedGrid ("block_" ++ padding ++ digits)

run_cmd liftTermElabM do
  let env ← getEnv
  let mut next := 12001
  for i in [:13398] do
    let root := packedFactName i
    let some (.thmInfo info) := env.find? root |
      throwError "Missing packed numerical theorem {root}"
    unless info.type.isAppOfArity ``Eq 3 do
      throwError "Packed fact is not a closed equality: {root}"
    let eqArgs := info.type.getAppArgs
    unless eqArgs[0]!.isConstOf ``Nat do
      throwError "Packed fact has a different equality type: {root}"
    let lhs := eqArgs[1]!
    unless lhs.isAppOfArity ``ButheRepair.PackedMoments.packedSummary 2 do
      throwError "Packed fact has a different numerical provider: {root}"
    let lhsArgs := lhs.getAppArgs
    let some lo := (← Meta.whnf lhsArgs[0]!).rawNatLit? |
      throwError "Nonliteral block start: {root}"
    let some length := (← Meta.whnf lhsArgs[1]!).rawNatLit? |
      throwError "Nonliteral block length: {root}"
    let some word := (← Meta.whnf eqArgs[2]!).rawNatLit? |
      throwError "Nonliteral recorded packed word: {root}"
    unless lo == next && 1 ≤ length && length ≤ 1024 do
      throwError "Gap, duplicate, or unsupported block geometry: {root}"
    unless word / 100000000000000 ≤ length do
      throwError "Claimed count exceeds block length: {root}"
    next := lo + length
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
      throwError "Nonstandard numerical axiom {root}: {axioms}"
  unless next == 10000001 do
    throwError "The final integer 10000000 was not covered"
  for root in #[`ButheRepair.PackedMoments.packedSummary_correct,
      `ButheRepair.PackedMoments.decode_packed,
      `ButheRepair.PackedMoments.packedSummary_lt_u64,
      `ButheRepair.PackedMoments.recorded_bounds] do
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
      throwError "Nonstandard packed-math axiom {root}: {axioms}"
  logInfo "BUTHE_PACKED_ALL13398_TYPES_STD3_CONTIGUOUS_12001_TO10000000_PASS"
  logInfo "BUTHE_PACKED_AUDIT_KERNEL_ONLY_NOT_SOURCE_PV"
