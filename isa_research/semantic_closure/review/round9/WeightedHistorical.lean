import WeightedCover

namespace RoundEight.WeightedCover

/-- Replacing the earlier finite prime witnesses by the verified minimum-cost pool
    gives the same downstream divisor-sum inequality under the original analytic input. -/
theorem historical (dusart : Dusart2018.v1.proposition_5_4) {n : Nat} (large : 10712529≤n) :
    ISAConsumer.HistoricalBound n := by
  have finite : BinaryLCM.FiniteCover := by
    intro x lo hi
    obtain ⟨q,_,p,left,right⟩ := covers x lo hi
    exact ⟨q,p,left,right⟩
  obtain ⟨m,below,gain⟩ := BinaryLCM.quantitative_of_finite finite dusart n large
  refine ⟨m,?_,below,gain⟩
  by_contra! zero
  obtain rfl : m=0 := by omega
  simp only [ArithmeticFunction.map_zero,Nat.cast_zero] at gain
  exact (not_lt_of_ge (by positivity)) gain

#print axioms historical
end RoundEight.WeightedCover
