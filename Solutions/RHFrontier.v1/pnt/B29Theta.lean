/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import Better
import FinitePsiThetaPunctured
import Lean

/-! Kernel-only numerical specialization. The puncture at floor1422 is excluded
by the actual cube-child domain; no false global finite .8 band is asserted. -/
namespace RHFrontier.PNT.B29Theta
open Real FinitePsiTheta

theorem punctured_band : Punctured.PuncturedBand (4 / 5) := by
  intro t ht hT safe
  exact PsiFast.outside_critical t ht hT safe

theorem cube_band : Punctured.CubeLowerBand (4 / 5) := by
  exact Punctured.punctured_to_cube punctured_band

theorem actual_theta (band : ButheNumerics.v1.eq_6_2) (main : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    Complete.fullDeviation (4 / 5) x ≤ x - Chebyshev.theta x := by
  exact Punctured.theta_bound cube_band band main hx hX

theorem strict_published (band : ButheNumerics.v1.eq_6_2) (main : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    Complete.fullDeviation (81 / 100) x < Complete.fullDeviation (4 / 5) x ∧
      Complete.fullDeviation (4 / 5) x ≤ x - Chebyshev.theta x := by
  exact Punctured.strict_published_theta (by norm_num) cube_band band main hx hX

theorem exact_published_gain {x : ℝ} (hx : 0 ≤ x) :
    Complete.fullMass (4 / 5) x - Complete.fullMass (81 / 100) x =
      (1 / 100 : ℝ) * root x 6 := by
  have gain := Parametric.exact_gain (4 / 5) hx
  norm_num only [show (81 / 100 : ℝ) - 4 / 5 = 1 / 100 by norm_num] at gain
  exact gain

theorem strict_old_source (band : ButheNumerics.v1.eq_6_2) (main : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    Complete.fullDeviation (8033 / 10000) x < Complete.fullDeviation (4 / 5) x ∧
      Complete.fullDeviation (4 / 5) x ≤ x - Chebyshev.theta x := by
  exact Punctured.strict_update_theta (by norm_num) cube_band band main hx hX

theorem exact_old_source_gain {x : ℝ} (hx : 0 ≤ x) :
    Complete.fullMass (4 / 5) x - Complete.fullMass (8033 / 10000) x =
      (33 / 10000 : ℝ) * root x 6 := by
  have gain := Parametric.exact_update_gain (8033 / 10000) (4 / 5) hx
  norm_num only [show (8033 / 10000 : ℝ) - 4 / 5 = 33 / 10000 by norm_num] at gain
  exact gain

theorem actual_table20 (band : ButheNumerics.v1.eq_6_2) (main : Buthe.v1.theorem_2_psi)
    (table : Buthe.v1.table_1_interval_bounds)
    {x : ℝ} (hx : 20000000000 ≤ x) (hX : x ≤ 40000000000) :
    -(75 / 100 : ℝ) * sqrt x + Complete.fullMass (4 / 5) x ≤
      x - Chebyshev.theta x := by
  exact Punctured.table20_bound cube_band band main table hx hX



#print axioms punctured_band

#print axioms cube_band

#print axioms actual_theta

#print axioms strict_published

#print axioms exact_published_gain

#print axioms strict_old_source

#print axioms exact_old_source_gain

#print axioms actual_table20

open Lean in
private def proofValue? : ConstantInfo → Option Expr
  | .thmInfo info => some info.value
  | .defnInfo info => some info.value
  | _ => none

open Lean in
private partial def valueClosure (env : Environment) (queue : List Name)
    (visited : NameSet := {}) : NameSet :=
  match queue with
  | [] => visited
  | name :: rest =>
    if visited.contains name then valueClosure env rest visited
    else
      let visited := visited.insert name
      match env.find? name with
      | some info => match proofValue? info with
        | some value => valueClosure env (value.getUsedConstants.toList ++ rest) visited
        | none => valueClosure env rest visited
      | none => valueClosure env rest visited

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open Lean in
run_cmd do
  let env ← getEnv
  let roots := #[``RHFrontier.PNT.B29Theta.punctured_band,
    ``RHFrontier.PNT.B29Theta.cube_band,
    ``RHFrontier.PNT.B29Theta.actual_theta,
    ``RHFrontier.PNT.B29Theta.strict_published,
    ``RHFrontier.PNT.B29Theta.exact_published_gain,
    ``RHFrontier.PNT.B29Theta.strict_old_source,
    ``RHFrontier.PNT.B29Theta.exact_old_source_gain,
    ``RHFrontier.PNT.B29Theta.actual_table20]
  for root in roots do
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
      throwError m!"Unexpected B29 theta axiom {root}: {axioms}"
  let edges := #[(``RHFrontier.PNT.B29Theta.punctured_band, ``PsiFast.outside_critical),
    (``RHFrontier.PNT.B29Theta.cube_band, ``RHFrontier.PNT.B29Theta.punctured_band),
    (``RHFrontier.PNT.B29Theta.actual_theta, ``RHFrontier.PNT.B29Theta.cube_band),
    (``RHFrontier.PNT.B29Theta.actual_table20, ``RHFrontier.PNT.B29Theta.cube_band)]
  for (parent, child) in edges do
    let some (.thmInfo info) := env.find? parent | throwError m!"Missing B29 theorem {parent}"
    unless info.value.getUsedConstants.contains child do
      throwError m!"B29 numerical edge unused {parent} -> {child}"
  let closure := valueClosure env [``RHFrontier.PNT.B29Theta.actual_theta, ``RHFrontier.PNT.B29Theta.actual_table20]
  for name in closure.toList do
    let text := name.toString
    if text.startsWith "RHFrontier.FinitePsiEndpointPV." || text.startsWith "Psi2." ||
        text.startsWith "RHFrontier.D30." then
      throwError m!"Source-first provider leaked into kernel-only specialization: {name}"
  logInfo "B29_THETA_AUDIT_PASS roots=8 edges=4 puncture-avoided actual-kernel-provider-used no-native no-PV-claim"

end RHFrontier.PNT.B29Theta
