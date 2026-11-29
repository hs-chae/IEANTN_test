/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import FinitePsiArithmetic

noncomputable section
open Real Finset
namespace RHFrontier.FinitePsiPV.LogBounds
open Model

theorem nat_div_bounds (a d : ℕ) (hd : 0 < d) :
    ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / d ∧
      (a : ℝ) / d ≤ ((a / d : ℕ) : ℝ) + 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlow : ((a / d : ℕ) : ℝ) * d ≤ a := by
    exact_mod_cast Nat.div_mul_le_self a d
  have hmod : ((a % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt a hd
  have heq : ((a % d : ℕ) : ℝ) + (d : ℝ) * (a / d : ℕ) = a := by
    exact_mod_cast Nat.mod_add_div a d
  constructor
  · exact (le_div_iff₀ hdR).2 hlow
  · apply (div_le_iff₀ hdR).2
    nlinarith

theorem quantizedPower_succ (z j : ℕ) :
    quantizedPower z (j + 1) = termStep z (quantizedPower z j) := by
  exact Function.iterate_succ_apply' (termStep z) j z

theorem quantizedPower_bounds (z j : ℕ) (hz : z ≤ 333333333) :
    (quantizedPower z j : ℝ) ≤
        1000000000 * ((z : ℝ) / 1000000000) ^ (2 * j + 1) ∧
      1000000000 * ((z : ℝ) / 1000000000) ^ (2 * j + 1) ≤
        (quantizedPower z j : ℝ) + 4 := by
  let y : ℝ := (z : ℝ) / 1000000000
  have hy0 : 0 ≤ y := by positivity
  have hy : y ≤ 1 / 3 := by
    have hzR : (3 : ℝ) * z ≤ 1000000000 := by
      exact_mod_cast (by omega : 3 * z ≤ 1000000000)
    dsimp [y]
    linarith
  have hy2 : y ^ 2 ≤ 1 / 9 := by nlinarith
  change (quantizedPower z j : ℝ) ≤ 1000000000 * y ^ (2 * j + 1) ∧
    1000000000 * y ^ (2 * j + 1) ≤ (quantizedPower z j : ℝ) + 4
  induction j with
  | zero => norm_num [quantizedPower, y]; constructor <;> linarith
  | succ j ih =>
    let t : ℕ := quantizedPower z j
    let q : ℕ := t * z / 1000000000
    let s : ℕ := q * z / 1000000000
    have hq : (q : ℝ) ≤ (t : ℝ) * y ∧ (t : ℝ) * y ≤ (q : ℝ) + 1 := by
      simpa [q, y, Nat.cast_mul, mul_div_assoc] using nat_div_bounds (t * z) 1000000000 (by decide)
    have hs : (s : ℝ) ≤ (q : ℝ) * y ∧ (q : ℝ) * y ≤ (s : ℝ) + 1 := by
      simpa [s, y, Nat.cast_mul, mul_div_assoc] using nat_div_bounds (q * z) 1000000000 (by decide)
    have hpow : y ^ (2 * (j + 1) + 1) = y ^ (2 * j + 1) * y ^ 2 := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add]
    rw [quantizedPower_succ]
    change (s : ℝ) ≤ 1000000000 * y ^ (2 * (j + 1) + 1) ∧
      1000000000 * y ^ (2 * (j + 1) + 1) ≤ (s : ℝ) + 4
    rw [hpow]
    have hqlo := mul_le_mul_of_nonneg_right hq.1 hy0
    have hqhi := mul_le_mul_of_nonneg_right hq.2 hy0
    have htlo := mul_le_mul_of_nonneg_right ih.1 (sq_nonneg y)
    have hthi := mul_le_mul_of_nonneg_right ih.2 (sq_nonneg y)
    dsimp only [t] at hqlo hqhi
    constructor <;> nlinarith

theorem atanhLower_series_bounds (z : ℕ) (hz : z ≤ 333333333) :
    (atanhLower z : ℝ) ≤
        2000000000 * ∑ i ∈ range 14,
          ((z : ℝ) / 1000000000) ^ (2 * i + 1) / (2 * i + 1) ∧
      2000000000 * (∑ i ∈ range 14,
          ((z : ℝ) / 1000000000) ^ (2 * i + 1) / (2 * i + 1)) ≤
        (atanhLower z : ℝ) + 52 := by
  let y : ℝ := (z : ℝ) / 1000000000
  let A : ℝ := ∑ i ∈ range 14, ((quantizedPower z i / (2 * i + 1) : ℕ) : ℝ)
  let B : ℝ := ∑ i ∈ range 14, y ^ (2 * i + 1) / (2 * i + 1)
  have hterm (i : ℕ) :
      ((quantizedPower z i / (2 * i + 1) : ℕ) : ℝ) ≤
          1000000000 * (y ^ (2 * i + 1) / (2 * i + 1)) ∧
        1000000000 * (y ^ (2 * i + 1) / (2 * i + 1)) ≤
          ((quantizedPower z i / (2 * i + 1) : ℕ) : ℝ) +
            (1 + 4 / ((2 : ℝ) * i + 1)) := by
    have hi : (0 : ℝ) < 2 * i + 1 := by positivity
    have hround := nat_div_bounds (quantizedPower z i) (2 * i + 1) (by omega)
    push_cast at hround
    have hpow := quantizedPower_bounds z i hz
    change (quantizedPower z i : ℝ) ≤ 1000000000 * y ^ (2 * i + 1) ∧
      1000000000 * y ^ (2 * i + 1) ≤ (quantizedPower z i : ℝ) + 4 at hpow
    have hlo := (div_le_div_of_nonneg_right hpow.1 hi.le)
    have hhi := (div_le_div_of_nonneg_right hpow.2 hi.le)
    constructor
    · simpa only [mul_div_assoc] using le_trans hround.1 hlo
    · simp only [add_div, mul_div_assoc] at hhi
      nlinarith [hround.2]
  have hsumlow := sum_le_sum (fun i (_ : i ∈ range 14) => (hterm i).1)
  have hsumhigh := sum_le_sum (fun i (_ : i ∈ range 14) => (hterm i).2)
  have hbudget : (∑ i ∈ range 14, (1 + 4 / ((2 : ℝ) * i + 1))) ≤ 26 := by
    norm_num [Finset.sum_range_succ]
  rw [← mul_sum] at hsumlow
  rw [sum_add_distrib, ← mul_sum] at hsumhigh
  have hout : (atanhLower z : ℝ) = 2 * A := by
    rw [atanhLower_eq_sum, Nat.cast_mul, Nat.cast_sum]
    norm_num [A]
  change (atanhLower z : ℝ) ≤ 2000000000 * B ∧
    2000000000 * B ≤ (atanhLower z : ℝ) + 52
  change A ≤ 1000000000 * B at hsumlow
  change 1000000000 * B ≤ A + _ at hsumhigh
  constructor <;> nlinarith

theorem atanhLower_log_bounds (z : ℕ) (hz : z ≤ 333333333) :
    (atanhLower z : ℝ) / 1000000000 ≤
        Real.log ((1 + (z : ℝ) / 1000000000) / (1 - (z : ℝ) / 1000000000)) ∧
      Real.log ((1 + (z : ℝ) / 1000000000) / (1 - (z : ℝ) / 1000000000)) ≤
        ((atanhLower z : ℝ) + 53) / 1000000000 := by
  let y : ℝ := (z : ℝ) / 1000000000
  let B : ℝ := ∑ i ∈ range 14, y ^ (2 * i + 1) / (2 * i + 1)
  have hy0 : 0 ≤ y := by positivity
  have hy : y ≤ 1 / 3 := by
    have hzR : (3 : ℝ) * z ≤ 1000000000 := by
      exact_mod_cast (by omega : 3 * z ≤ 1000000000)
    dsimp [y]
    linarith
  have hy1 : y < 1 := by linarith
  have hy2 : y ^ 2 ≤ 1 / 9 := by nlinarith
  have hden : 0 < 1 - y ^ 2 := by linarith
  have hpow := pow_le_pow_left₀ hy0 hy 29
  have htail : 2000000000 * (y ^ 29 / (1 - y ^ 2)) ≤ 1 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hden).2
    norm_num at hpow
    nlinarith
  have hs := atanhLower_series_bounds z hz
  change (atanhLower z : ℝ) ≤ 2000000000 * B ∧
    2000000000 * B ≤ (atanhLower z : ℝ) + 52 at hs
  have hlo := Real.sum_range_le_log_div hy0 hy1 14
  have hhi := Real.log_div_le_sum_range_add hy0 hy1 14
  change B ≤ 1 / 2 * Real.log ((1 + y) / (1 - y)) at hlo
  change 1 / 2 * Real.log ((1 + y) / (1 - y)) ≤ B + y ^ 29 / (1 - y ^ 2) at hhi
  change (atanhLower z : ℝ) / 1000000000 ≤ Real.log ((1 + y) / (1 - y)) ∧
    Real.log ((1 + y) / (1 - y)) ≤ ((atanhLower z : ℝ) + 53) / 1000000000
  constructor <;> nlinarith [hs.1, hs.2]

theorem log_ratio_rounding (x y : ℝ) (hy0 : 0 ≤ y) (hyx : y ≤ x)
    (hx : x ≤ 1 / 3) :
    Real.log ((1 + y) / (1 - y)) ≤ Real.log ((1 + x) / (1 - x)) ∧
      Real.log ((1 + x) / (1 - x)) ≤
        Real.log ((1 + y) / (1 - y)) + 3 * (x - y) := by
  have hx0 : 0 ≤ x := le_trans hy0 hyx
  have hy1 : y < 1 := by linarith
  have hx1 : x < 1 := by linarith
  have hxp : 0 < (1 + x) / (1 - x) := by positivity
  have hyp : 0 < (1 + y) / (1 - y) := by positivity
  have hrat : (1 + y) / (1 - y) ≤ (1 + x) / (1 - x) := by
    apply (div_le_div_iff₀ (by linarith : 0 < 1 - y) (by linarith : 0 < 1 - x)).2
    nlinarith
  constructor
  · exact Real.log_le_log hyp hrat
  · have h := Real.log_le_sub_one_of_pos (div_pos hxp hyp)
    rw [Real.log_div hxp.ne' hyp.ne'] at h
    have hd : 0 < (1 - x) * (1 + y) := by positivity
    have hdlo : 2 / 3 ≤ (1 - x) * (1 + y) := by nlinarith
    have hid : ((1 + x) / (1 - x)) / ((1 + y) / (1 - y)) - 1 =
        2 * (x - y) / ((1 - x) * (1 + y)) := by
      field_simp [show 1 - x ≠ 0 by linarith, show 1 + y ≠ 0 by linarith,
        show 1 - y ≠ 0 by linarith]
      <;> ring
    rw [hid] at h
    have hcap : 2 * (x - y) / ((1 - x) * (1 + y)) ≤ 3 * (x - y) := by
      apply (div_le_iff₀ hd).2
      nlinarith
    linarith

theorem rounded_atanh_log_bounds (a b : ℕ) (hb : 0 < b) (hab : 3 * a ≤ b) :
    let z := 1000000000 * a / b
    (atanhLower z : ℝ) / 1000000000 ≤
        Real.log ((1 + (a : ℝ) / b) / (1 - (a : ℝ) / b)) ∧
      Real.log ((1 + (a : ℝ) / b) / (1 - (a : ℝ) / b)) ≤
        ((atanhLower z : ℝ) + 64) / 1000000000 := by
  let z := 1000000000 * a / b
  let x : ℝ := (a : ℝ) / b
  let y : ℝ := (z : ℝ) / 1000000000
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hx0 : 0 ≤ x := by positivity
  have hx : x ≤ 1 / 3 := by
    have haR : (3 : ℝ) * a ≤ b := by exact_mod_cast hab
    dsimp [x]
    apply (div_le_iff₀ hbR).2
    linarith
  have hr := nat_div_bounds (1000000000 * a) b hb
  norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hr
  change (z : ℝ) ≤ 1000000000 * (a : ℝ) / b ∧
    1000000000 * (a : ℝ) / b ≤ (z : ℝ) + 1 at hr
  simp only [mul_div_assoc] at hr
  have hzlow : (z : ℝ) ≤ 1000000000 * x := hr.1
  have hzhi : 1000000000 * x ≤ (z : ℝ) + 1 := hr.2
  have hzN : 3 * z ≤ 1000000000 := by
    have : (3 : ℝ) * z ≤ 1000000000 := by nlinarith
    exact_mod_cast this
  have hz : z ≤ 333333333 := by omega
  have hy0 : 0 ≤ y := by positivity
  have hyx : y ≤ x := by dsimp [y]; linarith
  have hxy : x - y ≤ 1 / 1000000000 := by dsimp [y]; linarith
  have hatanh := atanhLower_log_bounds z hz
  have hround := log_ratio_rounding x y hy0 hyx hx
  change (atanhLower z : ℝ) / 1000000000 ≤ Real.log ((1 + x) / (1 - x)) ∧
    Real.log ((1 + x) / (1 - x)) ≤ ((atanhLower z : ℝ) + 64) / 1000000000
  change (atanhLower z : ℝ) / 1000000000 ≤ Real.log ((1 + y) / (1 - y)) ∧
    Real.log ((1 + y) / (1 - y)) ≤ ((atanhLower z : ℝ) + 53) / 1000000000 at hatanh
  constructor <;> linarith [hatanh.1, hatanh.2, hround.1, hround.2]

theorem binaryScale_spec_16383 (n : ℕ) (hn : 2 ≤ n) (hN : n ≤ 16383) :
    let pe := binaryScale (n + 1) n 1 0
    pe.1 = 2 ^ pe.2 ∧ pe.1 ≤ n ∧ n < 2 * pe.1 ∧ pe.2 ≤ 13 := by
  let pe := binaryScale (n + 1) n 1 0
  change pe.1 = 2 ^ pe.2 ∧ pe.1 ≤ n ∧ n < 2 * pe.1 ∧ pe.2 ≤ 13
  have h := binaryScale_spec_aux (n + 1) n 1 0 (by decide) (by omega) (by omega)
  have hk : pe.2 ≤ 13 := by
    by_contra hnot
    have h14 : 14 ≤ pe.2 := by omega
    have hpow : 2 ^ 14 ≤ 2 ^ pe.2 := Nat.pow_le_pow_right (by decide) h14
    have hNpow : 2 ^ pe.2 ≤ 16383 := by
      rw [← h.1]
      exact le_trans h.2.1 hN
    norm_num at hpow
    omega
  exact ⟨h.1, h.2.1, h.2.2.1, hk⟩

theorem logLower_spec (n : ℕ) (hn : 2 ≤ n) (hN : n ≤ 16383) :
    (logLower n : ℝ) / 1000000000 ≤ Real.log (n : ℝ) ∧
      Real.log (n : ℝ) ≤ ((logLower n : ℝ) + 896) / 1000000000 := by
  let pe := binaryScale (n + 1) n 1 0
  let p := pe.1
  let k := pe.2
  have hs := binaryScale_spec_16383 n hn hN
  change p = 2 ^ k ∧ p ≤ n ∧ n < 2 * p ∧ k ≤ 13 at hs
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
  have hkR : (k : ℝ) ≤ 13 := by exact_mod_cast hs.2.2.2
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

end RHFrontier.FinitePsiPV.LogBounds

#print axioms RHFrontier.FinitePsiPV.LogBounds.nat_div_bounds
#print axioms RHFrontier.FinitePsiPV.LogBounds.quantizedPower_succ
#print axioms RHFrontier.FinitePsiPV.LogBounds.quantizedPower_bounds
#print axioms RHFrontier.FinitePsiPV.LogBounds.atanhLower_series_bounds
#print axioms RHFrontier.FinitePsiPV.LogBounds.atanhLower_log_bounds
#print axioms RHFrontier.FinitePsiPV.LogBounds.log_ratio_rounding
#print axioms RHFrontier.FinitePsiPV.LogBounds.rounded_atanh_log_bounds
#print axioms RHFrontier.FinitePsiPV.LogBounds.binaryScale_spec_16383
#print axioms RHFrontier.FinitePsiPV.LogBounds.logLower_spec
