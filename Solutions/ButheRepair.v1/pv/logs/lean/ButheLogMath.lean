/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FiniteLogBounds

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Finset
namespace ButheRepair.LogPV.Math
open RHFrontier.FinitePsiPV.Model RHFrontier.FinitePsiPV.LogBounds

theorem binaryScale_spec_1e7 (n : ℕ) (hn : 2 ≤ n) (hN : n ≤ 10000000) :
    let pe := binaryScale (n + 1) n 1 0
    pe.1 = 2 ^ pe.2 ∧ pe.1 ≤ n ∧ n < 2 * pe.1 ∧ pe.2 ≤ 23 := by
  let pe := binaryScale (n + 1) n 1 0
  change pe.1 = 2 ^ pe.2 ∧ pe.1 ≤ n ∧ n < 2 * pe.1 ∧ pe.2 ≤ 23
  have h := binaryScale_spec_aux (n + 1) n 1 0 (by decide) (by omega) (by omega)
  have hk : pe.2 ≤ 23 := by
    by_contra hnot
    have h24 : 24 ≤ pe.2 := by omega
    have hpow : 2 ^ 24 ≤ 2 ^ pe.2 := Nat.pow_le_pow_right (by decide) h24
    have hNpow : 2 ^ pe.2 ≤ 10000000 := by
      rw [← h.1]
      exact le_trans h.2.1 hN
    norm_num at hpow
    omega
  exact ⟨h.1, h.2.1, h.2.2.1, hk⟩

/-- The unchanged 14-term source algorithm has 24 error contributions of at most64 units. -/
theorem logLower_spec_1e7 (n : ℕ) (hn : 2 ≤ n) (hN : n ≤ 10000000) :
    (logLower n : ℝ) / 1000000000 ≤ Real.log (n : ℝ) ∧
      Real.log (n : ℝ) ≤ ((logLower n : ℝ) + 1536) / 1000000000 := by
  let pe := binaryScale (n + 1) n 1 0
  let p := pe.1
  let k := pe.2
  have hs := binaryScale_spec_1e7 n hn hN
  change p = 2 ^ k ∧ p ≤ n ∧ n < 2 * p ∧ k ≤ 23 at hs
  have hp : 0 < p := by rw [hs.1]; positivity
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnp : 3 * (n - p) ≤ n + p := by omega
  have hround := rounded_atanh_log_bounds (n - p) (n + p) (by omega) hnp
  have htwo0 := rounded_atanh_log_bounds 1 3 (by decide) (by decide)
  have htwo : (atanhLower 333333333 : ℝ) / 1000000000 ≤ Real.log 2 ∧
      Real.log 2 ≤ ((atanhLower 333333333 : ℝ) + 64) / 1000000000 := by
    convert htwo0 using 1 <;> norm_num
  have hratio :
      (1 + ((n - p : ℕ) : ℝ) / (n + p : ℕ)) /
        (1 - ((n - p : ℕ) : ℝ) / (n + p : ℕ)) = (n : ℝ) / p := by
    rw [Nat.cast_sub hs.2.1, Nat.cast_add]
    field_simp [hpR.ne', show (n : ℝ) + p ≠ 0 by positivity]
    <;> ring
  rw [hratio] at hround
  have hlog : Real.log (n : ℝ) = (k : ℝ) * Real.log 2 + Real.log ((n : ℝ) / p) := by
    rw [Real.log_div hnR.ne' hpR.ne']
    have hlogp : Real.log (p : ℝ) = (k : ℝ) * Real.log 2 := by
      rw [hs.1, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    linarith
  have hkR : (k : ℝ) ≤ 23 := by exact_mod_cast hs.2.2.2
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have htwolo := mul_le_mul_of_nonneg_left htwo.1 hk0
  have htwohi := mul_le_mul_of_nonneg_left htwo.2 hk0
  have hout : (logLower n : ℝ) =
      (k : ℝ) * (atanhLower 333333333 : ℝ) +
        (atanhLower (1000000000 * (n - p) / (n + p)) : ℝ) := by
    simp only [logLower, Nat.cast_add, Nat.cast_mul]
    rfl
  change (atanhLower (1000000000 * (n - p) / (n + p)) : ℝ) / 1000000000 ≤
      Real.log ((n : ℝ) / p) ∧
    Real.log ((n : ℝ) / p) ≤
      ((atanhLower (1000000000 * (n - p) / (n + p)) : ℝ) + 64) / 1000000000 at hround
  constructor <;> nlinarith [hround.1, hround.2]

#print axioms binaryScale_spec_1e7
#print axioms logLower_spec_1e7
end ButheRepair.LogPV.Math
