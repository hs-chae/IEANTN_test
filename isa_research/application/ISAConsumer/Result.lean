import ISAIndependent.Application
import BinaryLCM.Math

namespace ISAConsumer
open FreshA64 FreshA64.Application

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Recheck every trial divisor and strict edge in the independently produced words. -/
theorem expected_checked : BinaryLCM.check 3273 89693 expected = true := by decide +kernel

def CoverIn (t : State) : Prop :=
  ∀ {x : ℝ}, 3273 ≤ x → x < 89693 →
    ∃ p ∈ readback t, Nat.Prime p ∧ x < p ∧ (p : ℝ) < x + x / 125

theorem returned_cover {s t : State} (h : Returned s t) : CoverIn t := by
  apply BinaryLCM.covered_of_returned (readback t)
  rw [h.buffer]
  exact expected_checked

def HistoricalBound (n : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m < Nat.lcmUpto n ∧
    (1 + 1 / (10 * (n : ℝ))) * (ArithmeticFunction.sigma 1 (Nat.lcmUpto n) : ℝ)
      < ArithmeticFunction.sigma 1 m

theorem quantitative_of_return {t : State} (hc : CoverIn t) (hd : Dusart2018.v1.proposition_5_4)
    (n : ℕ) (hn : 10712529 ≤ n) : HistoricalBound n := by
  have cover : BinaryLCM.FiniteCover := by
    intro x ha hb
    obtain ⟨p, _, hp⟩ := hc ha hb
    exact ⟨p, hp⟩
  obtain ⟨m, hm, hs⟩ := BinaryLCM.quantitative_of_finite cover hd n hn
  refine ⟨m, ?_, hm, hs⟩
  by_contra! hz
  have : m = 0 := by omega
  subst m
  simp only [ArithmeticFunction.map_zero, Nat.cast_zero] at hs
  exact (not_lt_of_ge (by positivity)) hs

/-- The same returned bytes attest both the finite cover and the historical real surplus. -/
theorem execution_and_quantitative (s : State) (e : Entry s) (p : FlatMap) (mp : MappingOK p)
    (hd : Dusart2018.v1.proposition_5_4) (n : ℕ) (hn : 10712529 ≤ n) :
    ∃ t, Returned s t ∧ (∃ fuel, runToIn p stop fuel s = some t) ∧
      CoverIn t ∧ HistoricalBound n := by
  obtain ⟨t, h⟩ := machine_returns s e
  have cover : CoverIn t := @returned_cover s t h
  exact ⟨t, h, h.path.terminatesIn h.pc p mp, cover, quantitative_of_return cover hd n hn⟩

end ISAConsumer
