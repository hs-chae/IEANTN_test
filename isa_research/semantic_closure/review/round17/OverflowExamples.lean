import OverflowStep
import TinyBoundary

namespace AddOverflow
open SemanticFP SemanticFP.Arm ExactTiny FreshFP
set_option exponentiation.threshold 4096
set_option maxRecDepth 65536

def scaled (m : ℚ) := m/pow2 (exponent m)*(2:ℚ)^52

theorem tie_arithmetic :
    let u := scaled overflowMidpoint
    ⌊u⌋₊=2^53-1 ∧ u-(⌊u⌋₊:ℕ)=1/2 ∧ Clause.eval (u-(⌊u⌋₊:ℕ)) ⌊u⌋₊ SemanticFPInput.roundClause=true ∧
    roundMantissa u=2^53 := by
  have e : exponent overflowMidpoint=1023 := exponent_of_binade (by norm_num [overflowMidpoint,pow2]) (by norm_num [overflowMidpoint,pow2])
  have u : scaled overflowMidpoint = 18014398509481983/2 := by rw [scaled,e]; norm_num [overflowMidpoint,pow2]
  dsimp only
  rw [u,roundMantissa,SemanticFPInput.clause_eq]
  simp [Clause.tieEven_eval]
  norm_num

theorem zero_error_overflows (fpsr : Nat) :
    let u := scaled (pow2 1024)
    u-(⌊u⌋₊:ℕ)=0 ∧ round false (pow2 1024) fpsr=some (0x7ff0000000000000,(fpsr ||| 4) ||| 16) := by
  have e : exponent (pow2 1024)=1024 := exponent_of_binade le_rfl (by norm_num [pow2])
  have u : scaled (pow2 1024)=(2:ℚ)^52 := by rw [scaled,e]; norm_num [pow2]
  dsimp only
  rw [u]
  refine ⟨by norm_num,?_⟩
  exact round_large false _ _ (by norm_num [overflowMidpoint,pow2])

theorem plus_tie (fpsr : Nat) :
    AddOverflow.lane 0x7fefffffffffffff 0x7c90000000000000 fpsr =
    some (0x7ff0000000000000,(fpsr ||| 4) ||| 16) := by
  obtain ⟨a,b,v,_⟩ := excluded_boundary fpsr
  have h : Domain 0x7fefffffffffffff 0x7c90000000000000 :=
    ⟨a,b,by rw [v,abs_of_pos threshold_pos]⟩
  simpa [v,infinity,not_lt_of_ge threshold_pos.le] using large_word h fpsr

theorem minus_tie (fpsr : Nat) :
    AddOverflow.lane 0xffefffffffffffff 0xfc90000000000000 fpsr =
    some (0xfff0000000000000,(fpsr ||| 4) ||| 16) := by
  have a : Normal 0xffefffffffffffff := by decide +kernel
  have b : Normal 0xfc90000000000000 := by decide +kernel
  have v := sum_units _ _ a b
  have n : units 0xffefffffffffffff+units 0xfc90000000000000= -(((2:ℤ)^54-1)*2^2044) := by decide +kernel
  rw [n] at v
  have eq : sum 0xffefffffffffffff 0xfc90000000000000= -overflowMidpoint := by rw [v]; norm_num [unit,overflowMidpoint,pow2]
  have h : Domain 0xffefffffffffffff 0xfc90000000000000 :=
    ⟨a,b,by rw [eq,abs_neg,abs_of_pos threshold_pos]⟩
  simpa [eq,infinity,threshold_pos] using large_word h fpsr

theorem equal_power (fpsr : Nat) :
    AddOverflow.lane 0x7fe0000000000000 0x7fe0000000000000 fpsr =
    some (0x7ff0000000000000,(fpsr ||| 4) ||| 16) := by
  have a : Normal 0x7fe0000000000000 := by decide +kernel
  have v := sum_units _ _ a a
  have n : units 0x7fe0000000000000+units 0x7fe0000000000000=(2:ℤ)^2098 := by decide +kernel
  rw [n] at v
  have eq : sum 0x7fe0000000000000 0x7fe0000000000000=pow2 1024 := by rw [v]; norm_num [unit,pow2]
  have h : Domain 0x7fe0000000000000 0x7fe0000000000000 :=
    ⟨a,a,by rw [eq]; norm_num [overflowMidpoint,pow2]⟩
  have positive : 0 < pow2 1024 := zpow_pos (by norm_num) _
  simpa [eq,infinity,not_lt_of_ge positive.le] using large_word h fpsr

end AddOverflow
