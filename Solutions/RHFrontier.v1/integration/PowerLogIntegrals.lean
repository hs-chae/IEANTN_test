/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import Mathlib

noncomputable section
open Real MeasureTheory
namespace RHFrontier.SignedLog

theorem continuous_pow_succ_mul_log (n : ℕ) :
    Continuous (fun u : ℝ => u ^ (n + 1) * Real.log u) := by
  convert ((continuous_id.pow n).mul Real.continuous_mul_log) using 1
  funext u
  simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
  rw [pow_succ]
  ring

theorem integral_pow_succ_mul_log_from_zero (n : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    (∫ u in (0 : ℝ)..τ, u ^ (n + 1) * Real.log u) =
      τ ^ (n + 2) * Real.log τ / ((n : ℝ) + 2) -
        τ ^ (n + 2) / ((n : ℝ) + 2) ^ 2 := by
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  have hcont : Continuous (fun u : ℝ =>
      u ^ (n + 2) * Real.log u / ((n : ℝ) + 2) -
        u ^ (n + 2) / ((n : ℝ) + 2) ^ 2) :=
    ((continuous_pow_succ_mul_log (n + 1)).div_const ((n : ℝ) + 2)).sub
      ((continuous_id.pow (n + 2)).div_const (((n : ℝ) + 2) ^ 2))
  have hd (u : ℝ) (hu : u ≠ 0) :
      HasDerivAt (fun x : ℝ =>
        x ^ (n + 2) * Real.log x / ((n : ℝ) + 2) -
          x ^ (n + 2) / ((n : ℝ) + 2) ^ 2)
        (u ^ (n + 1) * Real.log u) u := by
    have h := ((((hasDerivAt_id u).pow (n + 2)).mul
      (Real.hasDerivAt_log hu)).div_const ((n : ℝ) + 2)).sub
      (((hasDerivAt_id u).pow (n + 2)).div_const (((n : ℝ) + 2) ^ 2))
    apply h.congr_deriv
    simp only [id_eq, Pi.mul_apply, Pi.pow_apply, Nat.cast_add, Nat.cast_ofNat,
      show n + 2 - 1 = n + 1 by omega]
    field_simp [hu, hn]
    simp only [pow_succ, Pi.mul_apply, Pi.pow_apply, id_eq]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.le
    hcont.continuousOn (fun u hu => hd u hu.1.ne')
    ((continuous_pow_succ_mul_log n).intervalIntegrable 0 τ)
  simpa using h

#print axioms continuous_pow_succ_mul_log
#print axioms integral_pow_succ_mul_log_from_zero
end RHFrontier.SignedLog
