/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import PrimePowerFirstBlock
import FinitePsiThetaSourceConsumer

/-! Source-first ψ improvement with the complete existing first-block
prime-power correction. The seventh-root term and the exact lower-scale θ
difference are retained on both sides of the comparison, rather than dropped
to manufacture a gain over a loose old transfer. This is a pointwise improved
conditional envelope, not a claim of a globally optimal θ estimate. -/
namespace RHFrontier.PNT.FinitePsiTheta.Complete
open Real

noncomputable def fullMass (c x : ℝ) : ℝ :=
  massLower c x + root x 7 - (94 / 100 : ℝ) * sqrt (root x 7) +
    (FirstBlock.b x 5 - FirstBlock.b x 6)

noncomputable def fullDeviation (c x : ℝ) : ℝ :=
  fullMass c x - (94 / 100 : ℝ) * sqrt x

theorem seventh_domain {x : ℝ} (hx : (10 : ℝ)^10 ≤ x)
    (hX : x ≤ (12000 : ℝ)^3) : 11 < root x 7 ∧ root x 7 ≤ (10 : ℝ)^19 := by
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  constructor
  · rw [root, lt_rpow_inv_iff_of_pos (by norm_num) hx0 (by norm_num)]
    norm_num at hx ⊢
    linarith only [hx]
  · rw [root, rpow_inv_le_iff_of_pos hx0 (by norm_num) (by norm_num)]
    norm_num at hX ⊢
    linarith only [hX]

theorem seventh_lower (main : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    root x 7 - (94 / 100 : ℝ) * sqrt (root x 7) ≤ Chebyshev.psi (root x 7) := by
  obtain ⟨lo, hi⟩ := seventh_domain hx hX
  have bound := (abs_le.mp (main (root x 7) lo hi)).2
  linarith only [bound]

theorem previous_complete_mass (band : ButheNumerics.v1.eq_6_2)
    (main : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    fullMass (81 / 100) x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  have h : PublishedPsiBand := by rw [Source.published_band_same]; exact band
  obtain ⟨d2, d3⟩ := child_domains hx hX
  have lo2 := published_lower h d2.1 d2.2
  have lo3 := published_lower h (show 100 ≤ root x 3 by linarith only [d3.1])
    (show root x 3 ≤ 5 * 10 ^ (10 : ℕ) by linarith only [d3.2])
  have lo7 := seventh_lower main hx hX
  have cp := (FirstBlock.corrected_CP (show 1 ≤ x by norm_num at hx; linarith only [hx])).1
  unfold fullMass massLower
  linarith only [lo2, lo3, lo7, cp]

theorem actual_complete_mass (band : ButheNumerics.v1.eq_6_2)
    (main : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    fullMass (8033 / 10000) x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  have h : PublishedPsiBand := by rw [Source.published_band_same]; exact band
  obtain ⟨d2, d3⟩ := child_domains hx hX
  have lo2 := published_lower h d2.1 d2.2
  have lo3 := (abs_le.mp (Source.source_finite (root x 3) d3.1 d3.2)).1
  have lo7 := seventh_lower main hx hX
  have cp := (FirstBlock.corrected_CP (show 1 ≤ x by norm_num at hx; linarith only [hx])).1
  unfold fullMass massLower
  linarith only [lo2, lo3, lo7, cp]

theorem exact_complete_gain {x : ℝ} (hx : 0 ≤ x) :
    fullMass (8033 / 10000) x - fullMass (81 / 100) x =
      (67 / 10000 : ℝ) * root x 6 := by
  calc
    _ = massLower (8033 / 10000) x - massLower (81 / 100) x := by
      unfold fullMass
      ring
    _ = (67 / 10000 : ℝ) * sqrt (root x 3) := exact_mass_gain x
    _ = _ := by rw [Source.root_sqrt_three hx]

theorem full_stronger_than_loose {x : ℝ} (hx : (10 : ℝ)^10 ≤ x)
    (hX : x ≤ (12000 : ℝ)^3) (c : ℝ) : massLower c x < fullMass c x := by
  have low := (seventh_domain hx hX).1
  have hs : sqrt (root x 7) ≤ root x 7 :=
    sqrt_le_self_iff.mpr (Or.inr (by linarith only [low]))
  have delta := FirstBlock.b_antitone
    (show 1 ≤ x by norm_num at hx; linarith only [hx]) (m := 5) (n := 6)
    (by decide) (by decide)
  unfold fullMass
  linarith only [low, hs, delta]

theorem actual_complete_theta (band : ButheNumerics.v1.eq_6_2)
    (main : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    fullDeviation (81 / 100) x < fullDeviation (8033 / 10000) x ∧
      fullDeviation (8033 / 10000) x ≤ x - Chebyshev.theta x := by
  have mass := actual_complete_mass band main hx hX
  have hm := (abs_le.mp (main x (by norm_num at hx; linarith only [hx])
    (by norm_num at hX ⊢; linarith only [hX]))).1
  have gain := mass_gain_positive (lt_of_lt_of_le (by norm_num) hx)
  constructor
  · unfold fullDeviation fullMass
    linarith only [gain]
  · unfold fullDeviation
    linarith only [mass, hm]

theorem actual_complete_table_row (band : ButheNumerics.v1.eq_6_2)
    (main : Buthe.v1.theorem_2_psi) (table : Buthe.v1.table_1_interval_bounds)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ Buthe.v1.table_1)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3)
    (hl : p.1 ≤ x) (hu : x ≤ 2 * p.1) :
    p.2.1 * sqrt x + fullMass (81 / 100) x <
      p.2.1 * sqrt x + fullMass (8033 / 10000) x ∧
    p.2.1 * sqrt x + fullMass (8033 / 10000) x ≤ x - Chebyshev.theta x := by
  have mass := actual_complete_mass band main hx hX
  have hm := (le_div_iff₀ (sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) hx))).mp
    (table p hp x hl hu).1
  have gain := mass_gain_positive (lt_of_lt_of_le (by norm_num) hx)
  constructor
  · unfold fullMass
    linarith only [gain]
  · linarith only [mass, hm]

theorem actual_complete_table20 (band : ButheNumerics.v1.eq_6_2)
    (main : Buthe.v1.theorem_2_psi) (table : Buthe.v1.table_1_interval_bounds)
    {x : ℝ} (hx : 20000000000 ≤ x) (hX : x ≤ 40000000000) :
    -(75 / 100 : ℝ) * sqrt x + fullMass (81 / 100) x <
      -(75 / 100 : ℝ) * sqrt x + fullMass (8033 / 10000) x ∧
    -(75 / 100 : ℝ) * sqrt x + fullMass (8033 / 10000) x ≤ x - Chebyshev.theta x := by
  have hp : ((20000000000 : ℝ), (-(75 / 100) : ℝ), (64 / 100 : ℝ)) ∈
      Buthe.v1.table_1 := by norm_num [Buthe.v1.table_1]
  exact actual_complete_table_row band main table hp
    (by norm_num at hx ⊢; linarith only [hx])
    (by norm_num at hX ⊢; linarith only [hX]) hx
    (by norm_num; exact hX)

#print axioms seventh_domain
#print axioms seventh_lower
#print axioms previous_complete_mass
#print axioms actual_complete_mass
#print axioms exact_complete_gain
#print axioms full_stronger_than_loose
#print axioms actual_complete_theta
#print axioms actual_complete_table_row
#print axioms actual_complete_table20

open Lean in
run_cmd do
  let env ← getEnv
  let roots := #[``RHFrontier.PNT.FinitePsiTheta.Complete.seventh_domain,
    ``RHFrontier.PNT.FinitePsiTheta.Complete.seventh_lower,
    ``RHFrontier.PNT.FinitePsiTheta.Complete.previous_complete_mass,
    ``RHFrontier.PNT.FinitePsiTheta.Complete.actual_complete_mass,
    ``RHFrontier.PNT.FinitePsiTheta.Complete.exact_complete_gain,
    ``RHFrontier.PNT.FinitePsiTheta.Complete.full_stronger_than_loose,
    ``RHFrontier.PNT.FinitePsiTheta.Complete.actual_complete_theta,
    ``RHFrontier.PNT.FinitePsiTheta.Complete.actual_complete_table_row,
    ``RHFrontier.PNT.FinitePsiTheta.Complete.actual_complete_table20]
  for root in roots do
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
      throwError m!"Unexpected axiom in complete theta transfer {root}: {axioms}"
  let edges := #[
    (``RHFrontier.PNT.FinitePsiTheta.Complete.actual_complete_mass,
      ``RHFrontier.PNT.FinitePsiTheta.Source.source_finite),
    (``RHFrontier.PNT.FinitePsiTheta.Complete.actual_complete_theta,
      ``RHFrontier.PNT.FinitePsiTheta.Complete.actual_complete_mass),
    (``RHFrontier.PNT.FinitePsiTheta.Complete.actual_complete_table_row,
      ``RHFrontier.PNT.FinitePsiTheta.Complete.actual_complete_mass),
    (``RHFrontier.PNT.FinitePsiTheta.Complete.actual_complete_table20,
      ``RHFrontier.PNT.FinitePsiTheta.Complete.actual_complete_table_row)]
  for (parent, child) in edges do
    let some (.thmInfo info) := env.find? parent | throwError m!"Missing proof {parent}"
    unless info.value.getUsedConstants.contains child do
      throwError m!"Missing source-to-complete-theta proof edge {parent} -> {child}"
    logInfo m!"THETA_COMPLETE_EDGE {parent} -> {child}"
  let some (.thmInfo control) := env.find?
    ``RHFrontier.PNT.FinitePsiTheta.Complete.previous_complete_mass
    | throwError "Missing original finite-source-free control"
  if control.value.getUsedConstants.contains ``RHFrontier.PNT.FinitePsiTheta.Source.source_finite then
    throwError "New finite source leaked into the old .81 control"
  logInfo "THETA_COMPLETE_AUDIT_PASS roots=9 edges=4 first-block-retained finite-source-consumed no-native"

end RHFrontier.PNT.FinitePsiTheta.Complete
