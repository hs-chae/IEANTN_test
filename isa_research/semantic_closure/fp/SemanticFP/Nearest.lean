import SemanticFP.RoundCorrespondence

namespace SemanticFP
open Arm NormalizeSource

/-- Independent nearest-even criterion for the source integer significand. The
quantifier includes every natural grid point, on both sides of a halfway case. -/
theorem nearest_even_grid (u : ℚ) (hu : 0≤u) :
    (∀ k : Nat, |u-(roundMantissa u:ℚ)| ≤ |u-(k:ℚ)|) ∧
    (u-(⌊u⌋₊:ℕ)=1/2 → roundMantissa u % 2=0) := by
  let n := ⌊u⌋₊
  have lo : (n:ℚ) ≤ u := Nat.floor_le hu
  have hi : u < (n:ℚ)+1 := Nat.lt_floor_add_one _
  rw [mantissa_formula]
  change (∀ k : Nat, |u-((if u-(n:ℚ)>1/2 ∨ (u-(n:ℚ)=1/2 ∧ n%2=1) then n+1 else n : Nat):ℚ)| ≤
    |u-(k:ℚ)|) ∧ (u-(n:ℚ)=1/2 → (if u-(n:ℚ)>1/2 ∨ (u-(n:ℚ)=1/2 ∧ n%2=1) then n+1 else n)%2=0)
  split_ifs with h
  · have half : 1/2 ≤ u-(n:ℚ) := by rcases h with a|a; exact a.le; exact a.1.ge
    constructor
    · intro k
      rw [Nat.cast_add,Nat.cast_one,abs_of_nonpos (by linarith : u-((n:ℚ)+1)≤0)]
      by_cases ksmall : k≤n
      · have kq : (k:ℚ)≤n := by exact_mod_cast ksmall
        rw [abs_of_nonneg (by linarith : 0≤u-(k:ℚ))]; linarith
      · have kq : (n:ℚ)+1≤k := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge ksmall)
        rw [abs_of_nonpos (by linarith : u-(k:ℚ)≤0)]; linarith
    · intro equal
      rcases h with hh|hh
      · linarith
      · omega
  · have half : u-(n:ℚ) ≤ 1/2 := le_of_not_gt fun hh => h (Or.inl hh)
    constructor
    · intro k
      rw [abs_of_nonneg (by linarith : 0≤u-(n:ℚ))]
      by_cases ksmall : k≤n
      · have kq : (k:ℚ)≤n := by exact_mod_cast ksmall
        rw [abs_of_nonneg (by linarith : 0≤u-(k:ℚ))]; linarith
      · have kq : (n:ℚ)+1≤k := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge ksmall)
        rw [abs_of_nonpos (by linarith : u-(k:ℚ)≤0)]; linarith
    · intro equal
      have : n%2≠1 := fun odd => h (Or.inr ⟨equal,odd⟩)
      omega

end SemanticFP
