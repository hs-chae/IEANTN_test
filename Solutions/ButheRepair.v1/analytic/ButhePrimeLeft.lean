/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheAnalyticTransfer
import IEANTN.Vocabulary.PrimeThetaEvents

/-! Prime-left envelopes. The strict prime sum, the jump identity and the
real-cell identity are proved explicitly rather than silently substituting theta(q). -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set Finset
namespace ButheRepair.Analytic

noncomputable abbrev thetaLeft (q : ℕ) : ℝ := IEANTN.primeThetaLeft q

theorem prime_theta_left_eq_sub {q : ℕ} (hq : Nat.Prime q) :
    thetaLeft q = Chebyshev.theta (q : ℝ) - log (q : ℝ) := by
  unfold thetaLeft IEANTN.primeThetaLeft
  rw [Chebyshev.theta_eq_sum_primesLE, Nat.floor_natCast]
  have he := Finset.sum_erase_add (Nat.primesLE q) (fun p : ℕ => log (p : ℝ))
    (Nat.mem_primesLE.mpr ⟨le_rfl, hq⟩)
  linarith only [he]

theorem thetaLeft_eq_prev {q : ℕ} (hq : Nat.Prime q) :
    thetaLeft q = Chebyshev.theta ((q - 1 : ℕ) : ℝ) := by
  have hsets : (Nat.primesLE q).erase q = Nat.primesLE (q - 1) := by
    ext p
    simp only [Finset.mem_erase, Nat.mem_primesLE]
    have hq2 := hq.two_le
    constructor
    · rintro ⟨hne, hpq, hp⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨hpq, hp⟩
      exact ⟨by omega, by omega, hp⟩
  simp only [thetaLeft, IEANTN.primeThetaLeft, Chebyshev.theta_eq_sum_primesLE,
    Nat.floor_natCast, hsets]

theorem theta_eq_left_cell {q : ℕ} (hq : Nat.Prime q) {x : ℝ}
    (hx : ((q - 1 : ℕ) : ℝ) ≤ x) (hX : x < (q : ℝ)) :
    Chebyshev.theta x = thetaLeft q := by
  have hq1 : 1 ≤ q := hq.two_le.trans' (by decide)
  have hqcast : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hq1
  have hx0 : 0 ≤ x := (Nat.cast_nonneg (q - 1)).trans hx
  have hf : ⌊x⌋₊ = q - 1 := (Nat.floor_eq_iff hx0).mpr ⟨hx, by linarith only [hX, hqcast]⟩
  rw [Chebyshev.theta_eq_theta_coe_floor, hf, thetaLeft_eq_prev hq]

/-- A deliberately conservative analytic logarithm allowance, with no numerical leaf. -/
theorem log_le_sqrt_allowance {x : ℝ} (hx : (10 : ℝ)^7 ≤ x) :
    log x ≤ (4 / 49 : ℝ) * sqrt x := by
  have hx0 : 0 ≤ x := by norm_num at hx; linarith only [hx]
  have hr := root_ratio_le hx0 (q := 7) (by norm_num) (k := 4) (by decide)
    ((show (7 : ℝ)^(2 * 4) ≤ (10 : ℝ)^7 by norm_num).trans hx)
  have hl := Real.log_le_rpow_div hx0 (by norm_num : (0 : ℝ) < 1 / 4)
  have he : x ^ (1 / 4 : ℝ) = root x 4 := by norm_num [root]
  rw [he] at hl
  norm_num at hr hl
  linarith only [hr, hl]

/-- High-range prime-left consequence of the repaired right-continuous cap. -/
theorem prime_left_of_right {q : ℕ} (hq : Nat.Prime q)
    (hlo : (10 : ℝ)^7 ≤ (q : ℝ))
    (hcap : (q : ℝ) - Chebyshev.theta (q : ℝ) ≤
      (388157 / 200000 : ℝ) * sqrt (q : ℝ)) :
    (q : ℝ) - thetaLeft q < (21 / 10 : ℝ) * sqrt (q : ℝ) := by
  rw [prime_theta_left_eq_sub hq]
  have hl := log_le_sqrt_allowance hlo
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  linarith only [hcap, hl, sqrt_pos.mpr hq0]

#print axioms prime_theta_left_eq_sub
#print axioms theta_eq_left_cell
#print axioms log_le_sqrt_allowance
#print axioms prime_left_of_right
end ButheRepair.Analytic
