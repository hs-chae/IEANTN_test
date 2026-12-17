import Propagate
import IEANTN.Nodes.Dusart2018.v1.Conclusions

open ArithmeticFunction

theorem fromDusart (h : Dusart2018.v1.proposition_5_4) (n : ℕ) (hn : 89693 ^ 2 ≤ n) :
    ∃ m : ℕ, 0 < m ∧ m < Nat.lcmUpto n ∧
      (1 + (0.149 : ℝ) / n) * (sigma 1 (Nat.lcmUpto n) : ℝ) < (sigma 1 m : ℝ) := by
  have h5 : (5 : ℝ) ≤ Real.log 89693 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
    calc
      Real.exp 5 = Real.exp 1 ^ 5 := by rw [show (5 : ℝ) = (5 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      _ ≤ (3 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _
      _ ≤ _ := by norm_num
  exact Propagate.quantitative (c := 5) (X₀ := 89693) h (le_refl _) h5 (by exact_mod_cast hn)

#print axioms fromDusart
