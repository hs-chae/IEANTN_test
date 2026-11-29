/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FinitePsiThetaParametric

/-! Domain-sensitive provider adapters for the unchanged complete first block.
The cube children lie above2000, so the punctured provider's floor1422 exception
is irrelevant. No global .8 band on101..12000 is asserted. Source-first and
kernel-only numerical providers remain separate instantiations of this math. -/
namespace RHFrontier.PNT.FinitePsiTheta.Punctured
open Real

def PuncturedBand (γ : ℝ) : Prop := ∀ t : ℝ, 17 ≤ t → t < 16384 → ⌊t⌋₊ ≠ 1422 →
  |Chebyshev.psi t - t| ≤ γ * sqrt t

def CubeLowerBand (γ : ℝ) : Prop := ∀ x : ℝ, (10 : ℝ)^10 ≤ x → x ≤ (12000 : ℝ)^3 →
  root x 3 - γ * sqrt (root x 3) ≤ Chebyshev.psi (root x 3)

theorem child_range {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    2000 ≤ root x 3 ∧ root x 3 ≤ 12000 ∧ ⌊root x 3⌋₊ ≠ 1422 := by
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  have lower : 2000 ≤ root x 3 := by
    rw [root, le_rpow_inv_iff_of_pos (by norm_num) hx0 (by norm_num)]
    norm_num at hx ⊢
    linarith only [hx]
  have upper := (child_domains hx hX).2.2
  have floorLower : (2000 : ℕ) ≤ ⌊root x 3⌋₊ := Nat.le_floor lower
  exact ⟨lower, upper, by omega⟩

theorem finite_to_cube {γ : ℝ} (finite : Parametric.FiniteBand γ) : CubeLowerBand γ := by
  intro x hx hX
  obtain ⟨_, d3⟩ := child_domains hx hX
  have lower := (abs_le.mp (finite (root x 3) d3.1 d3.2)).1
  linarith only [lower]

theorem punctured_to_cube {γ : ℝ} (finite : PuncturedBand γ) : CubeLowerBand γ := by
  intro x hx hX
  obtain ⟨low, high, safe⟩ := child_range hx hX
  have lower := (abs_le.mp (finite (root x 3)
    (by linarith only [low]) (by linarith only [high]) safe)).1
  linarith only [lower]

theorem correction {γ : ℝ} (cube : CubeLowerBand γ)
    (band : ButheNumerics.v1.eq_6_2) (main : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    Complete.fullMass γ x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  have h : PublishedPsiBand := by rw [Source.published_band_same]; exact band
  have d2 := (child_domains hx hX).1
  have lo2 := published_lower h d2.1 d2.2
  have lo3 := cube x hx hX
  have lo7 := Complete.seventh_lower main hx hX
  have cp := (FirstBlock.corrected_CP (show 1 ≤ x by norm_num at hx; linarith only [hx])).1
  unfold Complete.fullMass massLower
  linarith only [lo2, lo3, lo7, cp]

theorem theta_bound {γ : ℝ} (cube : CubeLowerBand γ)
    (band : ButheNumerics.v1.eq_6_2) (main : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    Complete.fullDeviation γ x ≤ x - Chebyshev.theta x := by
  have mass := correction cube band main hx hX
  have hm := (abs_le.mp (main x (by norm_num at hx; linarith only [hx])
    (by norm_num at hX ⊢; linarith only [hX]))).1
  unfold Complete.fullDeviation
  linarith only [mass, hm]

theorem table_bound {γ : ℝ} (cube : CubeLowerBand γ)
    (band : ButheNumerics.v1.eq_6_2) (main : Buthe.v1.theorem_2_psi)
    (table : Buthe.v1.table_1_interval_bounds)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ Buthe.v1.table_1)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3)
    (hl : p.1 ≤ x) (hu : x ≤ 2 * p.1) :
    p.2.1 * sqrt x + Complete.fullMass γ x ≤ x - Chebyshev.theta x := by
  have mass := correction cube band main hx hX
  have hm := (le_div_iff₀ (sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) hx))).mp
    (table p hp x hl hu).1
  linarith only [mass, hm]

theorem table20_bound {γ : ℝ} (cube : CubeLowerBand γ)
    (band : ButheNumerics.v1.eq_6_2) (main : Buthe.v1.theorem_2_psi)
    (table : Buthe.v1.table_1_interval_bounds)
    {x : ℝ} (hx : 20000000000 ≤ x) (hX : x ≤ 40000000000) :
    -(75 / 100 : ℝ) * sqrt x + Complete.fullMass γ x ≤ x - Chebyshev.theta x := by
  have hp : ((20000000000 : ℝ), (-(75 / 100) : ℝ), (64 / 100 : ℝ)) ∈
      Buthe.v1.table_1 := by norm_num [Buthe.v1.table_1]
  exact table_bound cube band main table hp
    (by norm_num at hx ⊢; linarith only [hx])
    (by norm_num at hX ⊢; linarith only [hX]) hx
    (by norm_num; exact hX)

theorem strict_published_theta {γ : ℝ} (hγ : γ < 81 / 100) (cube : CubeLowerBand γ)
    (band : ButheNumerics.v1.eq_6_2) (main : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    Complete.fullDeviation (81 / 100) x < Complete.fullDeviation γ x ∧
      Complete.fullDeviation γ x ≤ x - Chebyshev.theta x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have gain := Parametric.exact_gain γ hx0.le
  have hr : 0 < root x 6 := rpow_pos_of_pos hx0 _
  have positive := mul_pos (sub_pos.mpr hγ) hr
  constructor
  · unfold Complete.fullDeviation
    linarith only [gain, positive]
  · exact theta_bound cube band main hx hX

theorem strict_update_theta {γold γnew : ℝ} (hγ : γnew < γold) (cube : CubeLowerBand γnew)
    (band : ButheNumerics.v1.eq_6_2) (main : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    Complete.fullDeviation γold x < Complete.fullDeviation γnew x ∧
      Complete.fullDeviation γnew x ≤ x - Chebyshev.theta x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have gain := Parametric.exact_update_gain γold γnew hx0.le
  have hr : 0 < root x 6 := rpow_pos_of_pos hx0 _
  have positive := mul_pos (sub_pos.mpr hγ) hr
  constructor
  · unfold Complete.fullDeviation
    linarith only [gain, positive]
  · exact theta_bound cube band main hx hX

#print axioms child_range
#print axioms finite_to_cube
#print axioms punctured_to_cube
#print axioms correction
#print axioms theta_bound
#print axioms table_bound
#print axioms table20_bound
#print axioms strict_published_theta
#print axioms strict_update_theta

open Lean in
private partial def leadingUses : Expr → List (String × Bool)
  | .lam name _ body _ => (name.toString, body.hasLooseBVar 0) :: leadingUses body
  | .mdata _ body => leadingUses body
  | _ => []

open Lean in
run_cmd do
  let env ← getEnv
  let roots := #[``RHFrontier.PNT.FinitePsiTheta.Punctured.child_range,
    ``RHFrontier.PNT.FinitePsiTheta.Punctured.finite_to_cube,
    ``RHFrontier.PNT.FinitePsiTheta.Punctured.punctured_to_cube,
    ``RHFrontier.PNT.FinitePsiTheta.Punctured.correction,
    ``RHFrontier.PNT.FinitePsiTheta.Punctured.theta_bound,
    ``RHFrontier.PNT.FinitePsiTheta.Punctured.table_bound,
    ``RHFrontier.PNT.FinitePsiTheta.Punctured.table20_bound,
    ``RHFrontier.PNT.FinitePsiTheta.Punctured.strict_published_theta,
    ``RHFrontier.PNT.FinitePsiTheta.Punctured.strict_update_theta]
  for root in roots do
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
      throwError m!"Unexpected punctured-domain theta axiom {root}: {axioms}"
  let some (.thmInfo info) := env.find? ``RHFrontier.PNT.FinitePsiTheta.Punctured.correction
    | throwError "Missing punctured correction"
  unless (leadingUses info.value).any (fun item => item.1=="cube" && item.2) do
    throwError "Cube-child numerical premise is not consumed"
  logInfo "PUNCTURED_THETA_AUDIT_PASS roots=9 cube-premise-used floor1422-exception-avoided no-global-point8-claim"

end RHFrontier.PNT.FinitePsiTheta.Punctured
