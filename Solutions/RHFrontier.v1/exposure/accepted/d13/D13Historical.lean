/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN controlled exposure participant D13; source-refinement integration
-/
import D13FapSlabs
import Mathlib.NumberTheory.PrimeCounting
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set
namespace FixedFap

abbrev primeAt := Nat.nth Nat.Prime
/-- Original finite gap input, CMS (1.15), with the same lower and upper
cutoffs and zero-based prime indexing. It is historical data, not RH. -/
def HistoricalPrimeGaps : Prop :=
  ∀ n : ℕ, 11 ≤ primeAt n → primeAt n ≤ 4000000000000000000 →
    (primeAt (n+1):ℝ)-(primeAt n:ℝ) < (log (primeAt n : ℝ))^2

theorem right_mono (c : ℝ) (hc : 0 ≤ c) :
    MonotoneOn (fun x : ℝ => x+c*sqrt x*log x) (Ici 1) := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  have hb1 : 1 ≤ b := hb
  have hla : 0 ≤ log a := log_nonneg ha1
  have hlog := log_le_log (by linarith : 0 < a) hab
  have hs := sqrt_le_sqrt hab
  have hsa := sqrt_nonneg a
  have hsb := sqrt_nonneg b
  exact add_le_add hab (mul_le_mul (mul_le_mul_of_nonneg_left hs hc) hlog hla (mul_nonneg hc hsb))

theorem log_le_three_quarters_sqrt (y : ℝ) (hy : 0 < y) :
    log y ≤ (3/4:ℝ)*sqrt y := by
  have hs := sqrt_pos.2 hy
  have hh := log_le_sub_one_of_pos (div_pos hs (exp_pos 1))
  rw [log_div hs.ne' (exp_pos 1).ne', log_exp, log_sqrt hy.le] at hh
  have he : (8/3:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have hm : sqrt y / exp 1 ≤ sqrt y / (8/3:ℝ) :=
    div_le_div_of_nonneg_left hs.le (by norm_num) he
  linarith

theorem small_end (c x : ℝ) (hc : (79/100:ℝ) ≤ c) (hx : 4 ≤ x) (hx11 : x < 11) :
    ∃ p : ℕ, Nat.Prime p ∧ x < (p:ℝ) ∧ (p:ℝ) < x+c*sqrt x*log x := by
  have main (a b s L : ℝ) (ha : 1 ≤ a) (hax : a ≤ x)
      (hs : 0 ≤ s) (hsq : s^2 ≤ a) (hL : 0 ≤ L) (hla : L ≤ log a)
      (hb : b < a+(79/100:ℝ)*s*L) : b < x+c*sqrt x*log x := by
    have hsroot : s ≤ sqrt a := (le_sqrt hs (by linarith)).2 hsq
    have hmon := right_mono c (by linarith) ha (show x ∈ Ici (1:ℝ) from by
      change 1 ≤ x
      linarith) hax
    have hm := mul_le_mul (mul_le_mul hc hsroot hs (by linarith)) hla hL
      (mul_nonneg (by linarith : 0 ≤ c) (sqrt_nonneg a))
    linarith
  by_cases h5 : x < 5
  · refine ⟨5, by decide, by exact_mod_cast h5, ?_⟩
    have hl := log_lb 1 (3/10) 4 6 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ])
    norm_num at hl
    exact main 4 5 2 (13/10) (by norm_num) hx (by norm_num) (by norm_num)
      (by norm_num) hl (by norm_num)
  · by_cases h7 : x < 7
    · refine ⟨7, by decide, by exact_mod_cast h7, ?_⟩
      have hl := log_lb 1 (3/5) 5 8 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num [Finset.sum_range_succ])
      norm_num at hl
      exact main 5 7 (11/5) (8/5) (by norm_num) (by linarith) (by norm_num) (by norm_num)
        (by norm_num) hl (by norm_num)
    · refine ⟨11, by decide, by exact_mod_cast hx11, ?_⟩
      have hl := log_lb 1 (47/50) 7 10 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num [Finset.sum_range_succ])
      norm_num at hl
      exact main 7 11 (66/25) (97/50) (by norm_num) (by linarith) (by norm_num) (by norm_num)
        (by norm_num) hl (by norm_num)

theorem historical_end (hg : HistoricalPrimeGaps) (c x : ℝ)
    (hc : (79/100:ℝ) ≤ c) (hx : 4 ≤ x) (hxhi : x ≤ exp 42) :
    ∃ p : ℕ, Nat.Prime p ∧ x < (p:ℝ) ∧ (p:ℝ) < x+c*sqrt x*log x := by
  by_cases hx11 : x < 11
  · exact small_end c x hc hx hx11
  have hx0 : 0 ≤ x := by linarith
  have hpInf := Nat.infinite_setOfPred_prime
  obtain ⟨i, hi⟩ := Nat.subset_range_nth (p := Nat.Prime) (show Nat.Prime 11 by decide)
  let m := ⌊x⌋₊ + 1
  let j := Nat.count Nat.Prime m
  have h11 : 11 < m := by
    have hf := (Nat.le_floor_iff' (a := x) (n := 11) (by decide)).2 (by exact_mod_cast (le_of_not_gt hx11))
    dsimp [m]; omega
  have hij : i < j := (Nat.lt_nth_iff_count_lt hpInf).2 (by simpa only [hi] using h11)
  let n := j - 1
  have hnj : n+1 = j := by dsimp [n]; omega
  have hin : i ≤ n := by dsimp [n]; omega
  have hpn11 : 11 ≤ primeAt n := by
    rw [← hi]
    exact (Nat.nth_monotone hpInf) hin
  have hpm : primeAt n < m := Nat.nth_lt_of_lt_count (by change n < j; omega)
  have hpx : (primeAt n : ℝ) ≤ x :=
    (Nat.le_floor_iff' (by omega : primeAt n ≠ 0)).1 (by dsimp [m] at hpm; omega)
  have hmn : m ≤ primeAt (n+1) := (Nat.count_le_iff_le_nth hpInf).1 (by change j ≤ n+1; omega)
  have hxnext : x < (primeAt (n+1):ℝ) := (Nat.floor_lt hx0).1 (by dsimp [m] at hmn; omega)
  have hexp : exp (42:ℝ) ≤ 4000000000000000000 :=
    (RHFrontier.Scalars.exp_nat_upper 42).trans (by norm_num)
  have hpnhi : primeAt n ≤ 4000000000000000000 := by
    exact_mod_cast (hpx.trans (hxhi.trans hexp))
  have hgap := hg n hpn11 hpnhi
  have hy : (11:ℝ) ≤ (primeAt n : ℝ) := by exact_mod_cast hpn11
  have hlog := log_le_three_quarters_sqrt (primeAt n) (by linarith)
  have hl : 0 ≤ log (primeAt n : ℝ) := log_nonneg (by linarith)
  have hc' : (3/4:ℝ) ≤ c := by linarith
  have hm := mul_le_mul_of_nonneg_right
    (hlog.trans (mul_le_mul_of_nonneg_right hc' (sqrt_nonneg (primeAt n)))) hl
  have hmon := right_mono c (by linarith) (show (primeAt n:ℝ) ∈ Ici 1 from by
    change (1:ℝ) ≤ (primeAt n:ℝ)
    linarith) (show x ∈ Ici 1 from by change 1 ≤ x; linarith) hpx
  exact ⟨primeAt (n+1), Nat.prime_nth_prime _, hxnext, by linarith⟩

#print axioms historical_end
end FixedFap
