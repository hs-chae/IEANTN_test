/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import BinaryLCM.SourceAlgorithm
import BinaryLCM.Producer

namespace BinaryLCM

/-- The same returned architectural state realizes the greedy search and
contains a witnessing prime for each real point of the finite interval. -/
theorem realized_cover : ∃ t : Cpu, Returned t ∧
    readback t = LCMSourcePV.PrimeCover.Math.run 125 512 3273 89693 ∧
    ∀ {x : ℝ}, 3273 ≤ x → x < 89693 →
      ∃ p ∈ readback t, Nat.Prime p ∧ x < p ∧ (p : ℝ) < x + x / 125 := by
  obtain ⟨t, hret, hwords⟩ := fixed_output_eq
  refine ⟨t, hret, hwords.trans greedy_output.symm, ?_⟩
  intro x hx htail
  exact covered_of_returned (readback t) (returned_checked hwords) hx htail

/-- Finite real-variable PrimeCover for the original 3273/125 producer. -/
theorem finite_from_binary : FiniteCover := by
  obtain ⟨_, _, _, covers⟩ := realized_cover
  intro x hx htail
  obtain ⟨p, _, hp⟩ := covers hx htail
  exact ⟨p, hp⟩

/-- The original 3273² onset and strict quantitative divisor-sum surplus, now
with the finite input supplied by the executed AArch64 producer. -/
theorem quantitative (hd : Dusart2018.v1.proposition_5_4) (n : ℕ) (hn : 10712529 ≤ n) :
    ∃ m : ℕ, m < Nat.lcmUpto n ∧
      (1 + 1 / (10 * (n : ℝ))) * (ArithmeticFunction.sigma 1 (Nat.lcmUpto n) : ℝ)
        < ArithmeticFunction.sigma 1 m :=
  quantitative_of_finite finite_from_binary hd n hn

/-- Unpack the positivity implicit in the historical strict surplus. -/
theorem quantitative_positive (hd : Dusart2018.v1.proposition_5_4)
    (n : ℕ) (hn : 10712529 ≤ n) :
    ∃ m : ℕ, 0 < m ∧ m < Nat.lcmUpto n ∧
      (1 + 1 / (10 * (n : ℝ))) * (ArithmeticFunction.sigma 1 (Nat.lcmUpto n) : ℝ)
        < ArithmeticFunction.sigma 1 m := by
  obtain ⟨m, hm, hs⟩ := quantitative hd n hn
  refine ⟨m, ?_, hm, hs⟩
  by_contra! hz
  have : m = 0 := by omega
  subst m
  simp only [ArithmeticFunction.map_zero, Nat.cast_zero] at hs
  exact (not_lt_of_ge (by positivity)) hs

end BinaryLCM
