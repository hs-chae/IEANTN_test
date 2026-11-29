/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import D30RestrictedSourceConsumer
import FinitePsiThetaPunctured

/-! The unchanged C source provides actual initialized intermediate words.
Its new restricted postcondition is proved by kernel postprocessing, not by
changing the C checker. Only cube children in [2000,12000] are used here. -/
namespace RHFrontier.PNT.FinitePsiTheta.SourceState
open Real

theorem restricted {t : ℝ} (ht : 2000 ≤ t) (hT : t ≤ 12000) :
    |Chebyshev.psi t - t| ≤ (712121 / 1000000 : ℝ) * sqrt t := by
  exact RHFrontier.D30.SourceState.psi_0712121 ht (by linarith only [hT])

theorem cube : Punctured.CubeLowerBand (712121 / 1000000) := by
  intro x hx hX
  obtain ⟨low, high, _⟩ := Punctured.child_range hx hX
  have lower := (abs_le.mp (restricted low high)).1
  linarith only [lower]

theorem correction (band : ButheNumerics.v1.eq_6_2)
    (main : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    Complete.fullMass (712121 / 1000000) x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  exact Punctured.correction cube band main hx hX

theorem theta_bound (band : ButheNumerics.v1.eq_6_2)
    (main : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    Complete.fullDeviation (712121 / 1000000) x ≤ x - Chebyshev.theta x := by
  exact Punctured.theta_bound cube band main hx hX

theorem table20_bound (band : ButheNumerics.v1.eq_6_2)
    (main : Buthe.v1.theorem_2_psi) (table : Buthe.v1.table_1_interval_bounds)
    {x : ℝ} (hx : 20000000000 ≤ x) (hX : x ≤ 40000000000) :
    -(75 / 100 : ℝ) * sqrt x + Complete.fullMass (712121 / 1000000) x ≤
      x - Chebyshev.theta x := by
  exact Punctured.table20_bound cube band main table hx hX

theorem exact_published_gain {x : ℝ} (hx : 0 ≤ x) :
    Complete.fullMass (712121 / 1000000) x - Complete.fullMass (81 / 100) x =
      (97879 / 1000000 : ℝ) * root x 6 := by
  have h := Parametric.exact_gain (712121 / 1000000) hx
  norm_num only [show (81 / 100 : ℝ) - 712121 / 1000000 = 97879 / 1000000 by norm_num] at h
  exact h

theorem exact_source_update_gain {x : ℝ} (hx : 0 ≤ x) :
    Complete.fullMass (712121 / 1000000) x - Complete.fullMass (8032351 / 10000000) x =
      (911141 / 10000000 : ℝ) * root x 6 := by
  have h := Parametric.exact_update_gain (8032351 / 10000000) (712121 / 1000000) hx
  norm_num only [show (8032351 / 10000000 : ℝ) - 712121 / 1000000 = 911141 / 10000000 by norm_num] at h
  exact h

theorem exact_kernel_update_gain {x : ℝ} (hx : 0 ≤ x) :
    Complete.fullMass (712121 / 1000000) x - Complete.fullMass (4 / 5) x =
      (87879 / 1000000 : ℝ) * root x 6 := by
  have h := Parametric.exact_update_gain (4 / 5) (712121 / 1000000) hx
  norm_num only [show (4 / 5 : ℝ) - 712121 / 1000000 = 87879 / 1000000 by norm_num] at h
  exact h

theorem strict_source_update (band : ButheNumerics.v1.eq_6_2)
    (main : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    Complete.fullDeviation (8032351 / 10000000) x <
        Complete.fullDeviation (712121 / 1000000) x ∧
      Complete.fullDeviation (712121 / 1000000) x ≤ x - Chebyshev.theta x := by
  exact Punctured.strict_update_theta (by norm_num) cube band main hx hX

#print axioms restricted
#print axioms cube
#print axioms correction
#print axioms theta_bound
#print axioms table20_bound
#print axioms exact_published_gain
#print axioms exact_source_update_gain
#print axioms exact_kernel_update_gain
#print axioms strict_source_update

open Lean in
run_cmd do
  let env ← getEnv
  let roots := #[``restricted, ``cube, ``correction, ``theta_bound, ``table20_bound,
    ``exact_published_gain, ``exact_source_update_gain, ``exact_kernel_update_gain,
    ``strict_source_update]
  for root in roots do
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
      throwError m!"Unexpected source-state theta axiom {root}: {axioms}"
  for (root, dependency) in #[
      (``restricted, ``RHFrontier.D30.SourceState.psi_0712121),
      (``cube, ``restricted), (``correction, ``cube),
      (``correction, ``Punctured.correction), (``theta_bound, ``cube),
      (``theta_bound, ``Punctured.theta_bound), (``table20_bound, ``cube),
      (``table20_bound, ``Punctured.table20_bound),
      (``strict_source_update, ``cube),
      (``strict_source_update, ``Punctured.strict_update_theta)] do
    let some (.thmInfo info) := env.find? root | throwError m!"Missing theta root {root}"
    unless info.value.getUsedConstants.contains dependency do
      throwError m!"Source-state theta value edge missing {root} -> {dependency}"
  logInfo "D30_STATE_THETA_AUDIT_PASS roots=9 source-and-generic-edges=10 restricted-child-domain no-C-checker-change"

end RHFrontier.PNT.FinitePsiTheta.SourceState
