import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Real Finset

lemma logLower {t : ℝ} (ht : 0 < t) : (t - 1)/t ≤ log t := by
  have e := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at e
  rw [sub_div, div_self ht.ne', one_div]
  linarith

/-- Finite exchange estimate. n is the scale, D bounds (p²+p+1)/n,
B bounds n/q, G bounds the scaled loss from rounding. -/
theorem exchangeGain (P Q : Finset ℝ) (n D B G w Y : ℝ)
    (hn : 0 < n) (hw : 0 < w) (hg : n * ((1-w)/w) ≤ G)
    (hp : ∀ p ∈ P, 0 < p ∧ p*(p+1)+1 ≤ n*D)
    (hq : ∀ q ∈ Q, 0 < q ∧ n/q ≤ B)
    (hy : w * (∏ p ∈ P, (1+1/(p*(p+1)))) / (∏ q ∈ Q, (1+1/q)) < Y) :
    1 + ((P.card : ℝ)/D - Q.card*B - G)/n < Y := by
  have lp : ∀ p ∈ P, 0 < 1+1/(p*(p+1)) := by
    intro p h
    have := (hp p h).1
    positivity
  have lq : ∀ q ∈ Q, 0 < 1+1/q := by
    intro q h
    have := (hq q h).1
    positivity
  have pp := prod_pos lp
  have pq := prod_pos lq
  have ly := Real.log_lt_log (div_pos (mul_pos hw pp) pq) hy
  rw [Real.log_div (mul_pos hw pp).ne' pq.ne', Real.log_mul hw.ne' pp.ne',
      Real.log_prod (fun i hi => (lp i hi).ne'),
      Real.log_prod (fun i hi => (lq i hi).ne')] at ly
  have L : (P.card : ℝ)/D ≤ n * ∑ p ∈ P, log (1+1/(p*(p+1))) := by
    rw [mul_sum]
    calc
      _ = ∑ _p ∈ P, (1:ℝ)/D := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := by
        apply sum_le_sum
        intro p h
        obtain ⟨h1,h2⟩ := hp p h
        have hd : 0 < D := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h2) hn.le
        calc
          1/D = n*(1/(n*D)) := by field_simp
          _ ≤ n*(1/(p*(p+1)+1)) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) h2) hn.le
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ hn.le
            refine le_trans ?_ (logLower (lp p h))
            apply le_of_eq
            field_simp
            ring
  have U : n * (∑ q ∈ Q, log (1+1/q)) ≤ Q.card*B := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _q ∈ Q, B := by
        apply sum_le_sum
        intro q h
        have e := Real.log_le_sub_one_of_pos (lq q h)
        have f := mul_le_mul_of_nonneg_left e hn.le
        rw [add_sub_cancel_left, ← mul_div_assoc, mul_one] at f
        exact f.trans (hq q h).2
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have W := mul_le_mul_of_nonneg_left (logLower hw) hn.le
  rw [show w-1 = -(1-w) by ring, neg_div, mul_neg] at W
  have H := Real.log_le_sub_one_of_pos ((div_pos (mul_pos hw pp) pq).trans hy)
  rw [add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ hn]
  linarith only [L,U,W,hg,mul_lt_mul_of_pos_left (ly.trans_le H) hn]

#print axioms exchangeGain
