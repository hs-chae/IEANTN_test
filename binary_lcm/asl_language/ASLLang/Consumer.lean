import ASLLang.Machine
import BinaryLCM.SourceAlgorithm

namespace BinaryLCM.LanguageReference
open BinaryLCM.Reference hiding tick readback

/-- The witness primes are read from the returned reference state. -/
theorem realized_cover : ∃ t : State, Post tick (project initialCpu) t ∧
    Reference.readback t = LCMSourcePV.PrimeCover.Math.run 125 512 3273 89693 ∧
    ∀ {x : ℝ}, 3273 ≤ x → x < 89693 →
       ∃ p ∈ Reference.readback t, Nat.Prime p ∧ x < p ∧ (p : ℝ) < x + x / 125 := by
  obtain ⟨t,ret,out⟩ := fixed_output_eq
  refine ⟨t,ret,out.trans greedy_output.symm,?_⟩
  intro x hx htail
  exact covered_of_returned (Reference.readback t) (returned_checked out) hx htail

theorem finite_from_binary : FiniteCover := by
  obtain ⟨t,_,_,cover⟩ := realized_cover
  intro x hx ht
  obtain ⟨p,_,hp⟩ := cover hx ht
  exact ⟨p,hp⟩

/-- Keep the exact same executed buffer in the finite cover and in the historical
six-prime argument. Dusart remains the original explicit analytic input. -/
theorem execution_and_quantitative (hd : Dusart2018.v1.proposition_5_4)
    (n : ℕ) (hn : 10712529 ≤ n) :
    ∃ t : State, Post tick (project initialCpu) t ∧
      (∀ {x : ℝ}, 3273 ≤ x → x < 89693 →
        ∃ p ∈ Reference.readback t, Nat.Prime p ∧ x < p ∧ (p : ℝ) < x + x / 125) ∧
      ∃ m : ℕ, 0 < m ∧ m < Nat.lcmUpto n ∧
        (1 + 1 / (10 * (n : ℝ))) * (ArithmeticFunction.sigma 1 (Nat.lcmUpto n) : ℝ)
          < ArithmeticFunction.sigma 1 m := by
  obtain ⟨t,ret,_,cover⟩ := realized_cover
  have finite : FiniteCover := by
    intro x hx ha
    obtain ⟨p,_,hp⟩ := cover hx ha
    exact ⟨p,hp⟩
  obtain ⟨m,hm,hs⟩ := quantitative_of_finite finite hd n hn
  refine ⟨t,ret,@cover,m,?_,hm,hs⟩
  by_contra! hz
  have : m = 0 := by omega
  subst m
  simp only [ArithmeticFunction.map_zero,Nat.cast_zero] at hs
  exact (not_lt_of_ge (by positivity)) hs

theorem quantitative (hd : Dusart2018.v1.proposition_5_4) (n : ℕ) (hn : 10712529 ≤ n) :
    ∃ m : ℕ, m < Nat.lcmUpto n ∧
      (1 + 1 / (10 * (n : ℝ))) * (ArithmeticFunction.sigma 1 (Nat.lcmUpto n) : ℝ)
        < ArithmeticFunction.sigma 1 m := by
  obtain ⟨_,_,_,m,_,hm,hs⟩ := execution_and_quantitative hd n hn
  exact ⟨m,hm,hs⟩

theorem quantitative_positive (hd : Dusart2018.v1.proposition_5_4)
    (n : ℕ) (hn : 10712529 ≤ n) :
    ∃ m : ℕ, 0 < m ∧ m < Nat.lcmUpto n ∧
      (1 + 1 / (10 * (n : ℝ))) * (ArithmeticFunction.sigma 1 (Nat.lcmUpto n) : ℝ)
        < ArithmeticFunction.sigma 1 m := by
  obtain ⟨_,_,_,hm⟩ := execution_and_quantitative hd n hn
  exact hm

end BinaryLCM.LanguageReference
