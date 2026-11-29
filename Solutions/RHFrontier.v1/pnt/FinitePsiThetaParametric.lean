/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FinitePsiThetaFirstBlock

/-! A source-independent numerical interface for updating the complete θ
transfer. A new source-verified finite coefficient supplies `FiniteBand γ`;
the analytic proof and all first-block terms remain unchanged. No proposed
coefficient or unverified source output is asserted in this module. -/
namespace RHFrontier.PNT.FinitePsiTheta.Parametric
open Real

def FiniteBand (γ : ℝ) : Prop := ∀ t : ℝ, 101 ≤ t → t ≤ 12000 →
  |Chebyshev.psi t - t| ≤ γ * sqrt t

theorem correction {γ : ℝ} (finite : FiniteBand γ)
    (band : ButheNumerics.v1.eq_6_2) (main : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    Complete.fullMass γ x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  have h : PublishedPsiBand := by rw [Source.published_band_same]; exact band
  obtain ⟨d2, d3⟩ := child_domains hx hX
  have lo2 := published_lower h d2.1 d2.2
  have lo3 := (abs_le.mp (finite (root x 3) d3.1 d3.2)).1
  have lo7 := Complete.seventh_lower main hx hX
  have cp := (FirstBlock.corrected_CP (show 1 ≤ x by norm_num at hx; linarith only [hx])).1
  unfold Complete.fullMass massLower
  linarith only [lo2, lo3, lo7, cp]

theorem exact_gain (γ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Complete.fullMass γ x - Complete.fullMass (81 / 100) x =
      (81 / 100 - γ) * root x 6 := by
  calc
    _ = (81 / 100 - γ) * sqrt (root x 3) := by
      unfold Complete.fullMass massLower
      ring
    _ = _ := by rw [Source.root_sqrt_three hx]

theorem exact_update_gain (γold γnew : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Complete.fullMass γnew x - Complete.fullMass γold x =
      (γold - γnew) * root x 6 := by
  calc
    _ = (γold - γnew) * sqrt (root x 3) := by
      unfold Complete.fullMass massLower
      ring
    _ = _ := by rw [Source.root_sqrt_three hx]

theorem theta_bound {γ : ℝ} (finite : FiniteBand γ)
    (band : ButheNumerics.v1.eq_6_2) (main : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    Complete.fullDeviation γ x ≤ x - Chebyshev.theta x := by
  have mass := correction finite band main hx hX
  have hm := (abs_le.mp (main x (by norm_num at hx; linarith only [hx])
    (by norm_num at hX ⊢; linarith only [hX]))).1
  unfold Complete.fullDeviation
  linarith only [mass, hm]

theorem table_bound {γ : ℝ} (finite : FiniteBand γ)
    (band : ButheNumerics.v1.eq_6_2) (main : Buthe.v1.theorem_2_psi)
    (table : Buthe.v1.table_1_interval_bounds)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ Buthe.v1.table_1)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3)
    (hl : p.1 ≤ x) (hu : x ≤ 2 * p.1) :
    p.2.1 * sqrt x + Complete.fullMass γ x ≤ x - Chebyshev.theta x := by
  have mass := correction finite band main hx hX
  have hm := (le_div_iff₀ (sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) hx))).mp
    (table p hp x hl hu).1
  linarith only [mass, hm]

theorem table20_bound {γ : ℝ} (finite : FiniteBand γ)
    (band : ButheNumerics.v1.eq_6_2) (main : Buthe.v1.theorem_2_psi)
    (table : Buthe.v1.table_1_interval_bounds)
    {x : ℝ} (hx : 20000000000 ≤ x) (hX : x ≤ 40000000000) :
    -(75 / 100 : ℝ) * sqrt x + Complete.fullMass γ x ≤ x - Chebyshev.theta x := by
  have hp : ((20000000000 : ℝ), (-(75 / 100) : ℝ), (64 / 100 : ℝ)) ∈
      Buthe.v1.table_1 := by norm_num [Buthe.v1.table_1]
  exact table_bound finite band main table hp
    (by norm_num at hx ⊢; linarith only [hx])
    (by norm_num at hX ⊢; linarith only [hX]) hx
    (by norm_num; exact hX)

theorem strict_published_theta {γ : ℝ} (hγ : γ < 81 / 100) (finite : FiniteBand γ)
    (band : ButheNumerics.v1.eq_6_2) (main : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    Complete.fullDeviation (81 / 100) x < Complete.fullDeviation γ x ∧
      Complete.fullDeviation γ x ≤ x - Chebyshev.theta x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have gain := exact_gain γ hx0.le
  have hr : 0 < root x 6 := rpow_pos_of_pos hx0 _
  have positive := mul_pos (sub_pos.mpr hγ) hr
  constructor
  · unfold Complete.fullDeviation
    linarith only [gain, positive]
  · exact theta_bound finite band main hx hX

theorem strict_update_theta {γold γnew : ℝ} (hγ : γnew < γold)
    (finite : FiniteBand γnew)
    (band : ButheNumerics.v1.eq_6_2) (main : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    Complete.fullDeviation γold x < Complete.fullDeviation γnew x ∧
      Complete.fullDeviation γnew x ≤ x - Chebyshev.theta x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have gain := exact_update_gain γold γnew hx0.le
  have hr : 0 < root x 6 := rpow_pos_of_pos hx0 _
  have positive := mul_pos (sub_pos.mpr hγ) hr
  constructor
  · unfold Complete.fullDeviation
    linarith only [gain, positive]
  · exact theta_bound finite band main hx hX

theorem source_band_08033 : FiniteBand (8033 / 10000) := by
  intro t ht hT
  exact Source.source_finite t ht hT

theorem source_theta_08033 (band : ButheNumerics.v1.eq_6_2)
    (main : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    Complete.fullDeviation (81 / 100) x < Complete.fullDeviation (8033 / 10000) x ∧
      Complete.fullDeviation (8033 / 10000) x ≤ x - Chebyshev.theta x := by
  exact strict_published_theta (by norm_num) source_band_08033 band main hx hX

#print axioms correction
#print axioms exact_gain
#print axioms exact_update_gain
#print axioms theta_bound
#print axioms table_bound
#print axioms table20_bound
#print axioms strict_published_theta
#print axioms strict_update_theta
#print axioms source_band_08033
#print axioms source_theta_08033

open Lean in
private partial def leadingUses : Expr → List (String × Bool)
  | .lam name _ body _ => (name.toString, body.hasLooseBVar 0) :: leadingUses body
  | .mdata _ body => leadingUses body
  | _ => []

open Lean in
run_cmd do
  let env ← getEnv
  let roots := #[``RHFrontier.PNT.FinitePsiTheta.Parametric.correction,
    ``RHFrontier.PNT.FinitePsiTheta.Parametric.exact_gain,
    ``RHFrontier.PNT.FinitePsiTheta.Parametric.exact_update_gain,
    ``RHFrontier.PNT.FinitePsiTheta.Parametric.theta_bound,
    ``RHFrontier.PNT.FinitePsiTheta.Parametric.table_bound,
    ``RHFrontier.PNT.FinitePsiTheta.Parametric.table20_bound,
    ``RHFrontier.PNT.FinitePsiTheta.Parametric.strict_published_theta,
    ``RHFrontier.PNT.FinitePsiTheta.Parametric.strict_update_theta,
    ``RHFrontier.PNT.FinitePsiTheta.Parametric.source_band_08033,
    ``RHFrontier.PNT.FinitePsiTheta.Parametric.source_theta_08033]
  for root in roots do
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
      throwError m!"Unexpected parametric theta axiom {root}: {axioms}"
  let some (.thmInfo proofInfo) := env.find? ``RHFrontier.PNT.FinitePsiTheta.Parametric.correction
    | throwError "Missing parametric correction proof"
  for name in ["finite", "band", "main"] do
    unless (leadingUses proofInfo.value).any (fun item => item.1==name && item.2) do
      throwError m!"Parametric numerical/source premise is unused: {name}"
  let edges := #[
    (``RHFrontier.PNT.FinitePsiTheta.Parametric.theta_bound,
      ``RHFrontier.PNT.FinitePsiTheta.Parametric.correction),
    (``RHFrontier.PNT.FinitePsiTheta.Parametric.table_bound,
      ``RHFrontier.PNT.FinitePsiTheta.Parametric.correction),
    (``RHFrontier.PNT.FinitePsiTheta.Parametric.source_band_08033,
      ``RHFrontier.PNT.FinitePsiTheta.Source.source_finite),
    (``RHFrontier.PNT.FinitePsiTheta.Parametric.source_theta_08033,
      ``RHFrontier.PNT.FinitePsiTheta.Parametric.source_band_08033)]
  for (parent, child) in edges do
    let some (.thmInfo info) := env.find? parent | throwError m!"Missing parametric proof {parent}"
    unless info.value.getUsedConstants.contains child do
      throwError m!"Missing parametric source/math proof edge {parent} -> {child}"
  logInfo "THETA_PARAMETRIC_AUDIT_PASS roots=10 edges=4 actual-finite-input-used future-coefficients-unasserted no-native"

end RHFrontier.PNT.FinitePsiTheta.Parametric
