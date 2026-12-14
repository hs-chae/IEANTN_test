import Accounting
namespace RoundFourteen

theorem number_of_divisions (prior : Option Event) (xs : List Event) :
    xs.length = (tally prior xs).bounds + (tally prior xs).tests + (tally prior xs).guards := by
  induction xs generalizing prior with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨s,n,d⟩ := e
    specialize ih (some ⟨s,n,d⟩)
    cases s <;> simp only [List.length_cons,tally,increment,Totals.plus] <;> omega

end RoundFourteen
