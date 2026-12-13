import ISAConsumer.Result
import ISAIndependent.Application.Additional
namespace ISAConsumer
open FreshA64 FreshA64.Application

/-- The standalone number-theoretic conclusion has a concrete ELF-loaded producer. -/
theorem quantitative_positive (hd : Dusart2018.v1.proposition_5_4) (n : ℕ)
    (hn : 10712529 ≤ n) : HistoricalBound n := by
  obtain ⟨_, _, _, _, hm⟩ := execution_and_quantitative canonicalEntry canonicalEntry_ok
    exampleMap exampleMap_ok hd n hn
  exact hm

end ISAConsumer
