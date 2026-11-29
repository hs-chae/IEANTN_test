/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Nodes.FinitePsiThetaFrontier.v1.Conclusions
import IEANTN.Nodes.FinitePsiSource.v1.Conclusions
import FinitePsiThetaFirstBlock
import Lean

/-! Proposed canonical graph wrappers. The finite canonical provider is an
actually used argument, so a network edge is not created by an unused premise.
The separately compiled source theorem supplies that provider in its own node. -/
namespace RHFrontier.NetworkFinitePsiTheta
open Real PNT.FinitePsiTheta

theorem power_correction (finite : FinitePsiSource.v1.psi_08033)
    (band : ButheNumerics.v1.eq_6_2) (main : Buthe.v1.theorem_2_psi) :
    FinitePsiThetaFrontier.v1.power_correction := by
  intro x hx hX
  change Complete.fullMass (8033 / 10000) x ≤ Chebyshev.psi x - Chebyshev.theta x
  have h : PublishedPsiBand := by rw [Source.published_band_same]; exact band
  obtain ⟨d2, d3⟩ := child_domains hx hX
  have lo2 := published_lower h d2.1 d2.2
  have lo3 := (abs_le.mp (finite (root x 3) d3.1 d3.2)).1
  have lo7 := Complete.seventh_lower main hx hX
  have cp := (PNT.FirstBlock.corrected_CP
    (show 1 ≤ x by norm_num at hx; linarith only [hx])).1
  unfold Complete.fullMass massLower
  linarith only [lo2, lo3, lo7, cp]

theorem exact_gain : FinitePsiThetaFrontier.v1.exact_gain := by
  intro x hx
  change Complete.fullMass (8033 / 10000) x - Complete.fullMass (81 / 100) x =
    (67 / 10000 : ℝ) * root x 6
  exact Complete.exact_complete_gain hx

theorem theta_deviation (mass : FinitePsiThetaFrontier.v1.power_correction)
    (main : Buthe.v1.theorem_2_psi) : FinitePsiThetaFrontier.v1.theta_deviation := by
  intro x hx hX
  have hp := mass x hx hX
  have hm := (abs_le.mp (main x (by norm_num at hx; linarith only [hx])
    (by norm_num at hX ⊢; linarith only [hX]))).1
  change FinitePsiThetaFrontier.v1.mass (8033 / 10000) x - (94 / 100 : ℝ) * sqrt x ≤
    x - Chebyshev.theta x
  linarith only [hp, hm]

theorem theta_strict (bound : FinitePsiThetaFrontier.v1.theta_deviation)
    (gain : FinitePsiThetaFrontier.v1.exact_gain) : FinitePsiThetaFrontier.v1.theta_strict := by
  intro x hx hX
  have hb := bound x hx hX
  have hg := gain x (le_trans (by norm_num) hx)
  have hr : 0 < FinitePsiThetaFrontier.v1.root x 6 :=
    rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) hx) _
  have positive : 0 < (67 / 10000 : ℝ) * FinitePsiThetaFrontier.v1.root x 6 := by positivity
  constructor
  · unfold FinitePsiThetaFrontier.v1.deviation
    linarith only [hg, positive]
  · exact hb

theorem table20_theta (mass : FinitePsiThetaFrontier.v1.power_correction)
    (table : Buthe.v1.table_1_interval_bounds) : FinitePsiThetaFrontier.v1.table20_theta := by
  intro x hx hX
  have hp := mass x (by norm_num at hx ⊢; linarith only [hx])
    (by norm_num at hX ⊢; linarith only [hX])
  have member : ((20000000000 : ℝ), (-(75 / 100) : ℝ), (64 / 100 : ℝ)) ∈
      Buthe.v1.table_1 := by norm_num [Buthe.v1.table_1]
  have hm := (table _ member x hx (by norm_num; exact hX)).1
  have divided := (le_div_iff₀ (sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) hx))).mp hm
  change -(75 / 100 : ℝ) * sqrt x + FinitePsiThetaFrontier.v1.mass (8033 / 10000) x ≤
    x - Chebyshev.theta x
  linarith only [hp, divided]

#print axioms power_correction
#print axioms exact_gain
#print axioms theta_deviation
#print axioms theta_strict
#print axioms table20_theta

open Lean in
private partial def leadingUses : Expr → List (String × Bool)
  | .lam name _ body _ => (name.toString, body.hasLooseBVar 0) :: leadingUses body
  | .mdata _ body => leadingUses body
  | _ => []

open Lean in
run_cmd do
  let env ← getEnv
  let roots := #[``RHFrontier.NetworkFinitePsiTheta.power_correction,
    ``RHFrontier.NetworkFinitePsiTheta.exact_gain,
    ``RHFrontier.NetworkFinitePsiTheta.theta_deviation,
    ``RHFrontier.NetworkFinitePsiTheta.theta_strict,
    ``RHFrontier.NetworkFinitePsiTheta.table20_theta]
  for root in roots do
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
      throwError m!"Nonstandard axiom in canonical theta root {root}: {axioms}"
  let some (.thmInfo power) := env.find? ``RHFrontier.NetworkFinitePsiTheta.power_correction
    | throwError "Missing canonical power proof"
  for name in ["finite", "band", "main"] do
    unless (leadingUses power.value).any (fun item => item.1==name && item.2) do
      throwError m!"Canonical numerical/source input is unused: {name}"
  let edges := #[
    (``RHFrontier.NetworkFinitePsiTheta.power_correction, ``RHFrontier.PNT.FirstBlock.corrected_CP),
    (``RHFrontier.NetworkFinitePsiTheta.exact_gain,
      ``RHFrontier.PNT.FinitePsiTheta.Complete.exact_complete_gain)]
  for (parent, child) in edges do
    let some (.thmInfo info) := env.find? parent | throwError m!"Missing root {parent}"
    unless info.value.getUsedConstants.contains child do
      throwError m!"Missing canonical mathematical edge {parent} -> {child}"
  logInfo "CANONICAL_THETA_AUDIT_PASS roots=5 finite-band-main-inputs-consumed no-native no-sorry"

end RHFrontier.NetworkFinitePsiTheta
