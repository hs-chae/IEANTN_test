import Visible

namespace RoundEight.MinimumCover

/-- A finite pool of witnesses for the original strict real inequalities. Additional
    nonprime entries in the pool are allowed; only a prime can witness an interval. -/
def Covers (pool : Finset Nat) : Prop :=
  ∀ x : ℝ, 3273≤x → x<89693 → ∃ q ∈ pool, Nat.Prime q ∧ x<q ∧ (q:ℝ)<x+x/125

def composite (q : Nat) : Bool :=
  (List.range 301).any fun d => decide (2≤d ∧ d<q ∧ q%d=0)

theorem composite_sound {q} (yes : composite q=true) : ¬Nat.Prime q := by
  simp only [composite,List.any_eq_true,decide_eq_true_eq] at yes
  obtain ⟨d,_,lo,hi,div⟩ := yes
  exact Nat.not_prime_of_dvd_of_ne (Nat.dvd_of_mod_eq_zero div) (by omega) (by omega)

end RoundEight.MinimumCover
