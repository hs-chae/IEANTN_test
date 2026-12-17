import Mathlib

-- A certificate for a block exchange. z is the normalized sigma ratio.
theorem block_bound (a r : ℕ) (z d l g : ℝ)
    (hd : 0 ≤ d) (hl : 0 ≤ l) (hg : 0 ≤ g)
    (hs : d + r*l ≤ 1)
    (hz : (1-d)*(1-l)^r*(1+g)^a ≤ z) :
    (1-(d+r*l))*(1+a*g) ≤ z := by
  have h1 : 1 - r*l ≤ (1-l)^r := by
    by_cases h : l ≤ 1
    · simpa only [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (show (-2 : ℝ) ≤ -l by linarith) r
    · have hr : r = 0 := by
        by_contra hr
        have hu : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
        nlinarith
      simp [hr]
  have h2 : 1 + a*g ≤ (1+g)^a :=
    one_add_mul_le_pow (by linarith) a
  have h3 : 0 ≤ (r:ℝ)*l := by positivity
  have h4 : 1-(d+r*l) ≤ (1-d)*(1-l)^r := by
    calc
      _ ≤ (1-d)*(1-r*l) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith)
  exact le_trans (mul_le_mul h4 h2 (by positivity) (by linarith)) hz

theorem linear_tail (n : ℝ) (hn : 9968^2 ≤ n) :
    1 + 5/n < (1-(1/n + 20*(1.063/n)))*(1+32*(0.88/n)) := by
  have hp : 0 < n := by linarith
  norm_num
  field_simp
  nlinarith

#print axioms block_bound
#print axioms linear_tail
