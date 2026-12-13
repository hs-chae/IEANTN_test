import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! Exact IEEE-754 binary64 value interpretation. No Lean Float or native evaluator is used.
The source/load and instruction associations are separate native proof obligations. -/
namespace ZeroFreeFFT.Binary64

def exponent (word : Nat) : Nat := (word / 2 ^ 52) % 2048

def fraction (word : Nat) : Nat := word % 2 ^ 52

def magnitude (word : Nat) : ℚ :=
  if exponent word = 0 then (fraction word : ℚ) / 2 ^ 1074
  else if 1075 ≤ exponent word then
    ((2 ^ 52 + fraction word : Nat) : ℚ) * (2 : ℚ) ^ (exponent word - 1075)
  else ((2 ^ 52 + fraction word : Nat) : ℚ) / (2 : ℚ) ^ (1075 - exponent word)

theorem magnitude_eq_ratio (word : Nat) : magnitude word =
    if exponent word = 0 then (fraction word : ℚ) / 2 ^ 1074
    else ((2 ^ 52 + fraction word : Nat) : ℚ) * (2 : ℚ) ^ exponent word / 2 ^ 1075 := by
  by_cases zero : exponent word = 0
  · simp [magnitude, zero]
  by_cases large : 1075 ≤ exponent word
  · have exponents : exponent word = (exponent word - 1075) + 1075 := by omega
    have powers : (2 : ℚ) ^ exponent word =
        (2 : ℚ) ^ (exponent word - 1075) * 2 ^ 1075 := by
      calc
        (2 : ℚ) ^ exponent word = 2 ^ ((exponent word - 1075) + 1075) :=
          congrArg (fun n => (2 : ℚ) ^ n) exponents
        _ = _ := pow_add _ _ _
    simp only [magnitude, if_neg zero, if_pos large]
    rw [powers]
    field_simp
  · have exponents : exponent word + (1075 - exponent word) = 1075 := by omega
    have powers : (2 : ℚ) ^ 1075 = (2 : ℚ) ^ exponent word * 2 ^ (1075 - exponent word) := by
      calc
        (2 : ℚ) ^ 1075 = 2 ^ (exponent word + (1075 - exponent word)) :=
          congrArg (fun n => (2 : ℚ) ^ n) exponents.symm
        _ = _ := pow_add _ _ _
    simp only [magnitude, if_neg zero, if_neg large]
    rw [powers]
    field_simp

def value (word : Nat) : ℚ :=
  if word / 2 ^ 63 = 0 then magnitude word else -magnitude word

def finite (word : Nat) : Bool := word < 2 ^ 64 && exponent word < 2047

def decode (word : Nat) : Option ℚ := if finite word then some (value word) else none

def encloses (lower upper : Nat) (exact : ℚ) : Bool :=
  finite lower && finite upper && value lower ≤ exact && exact ≤ value upper

theorem encloses_sound (lower upper : Nat) (exact : ℚ)
    (checked : encloses lower upper exact = true) :
    decode lower = some (value lower) ∧ decode upper = some (value upper) ∧
      value lower ≤ exact ∧ exact ≤ value upper := by
  simp only [encloses, Bool.and_eq_true, decide_eq_true_eq] at checked
  rcases checked with ⟨⟨⟨hl, hu⟩, hle⟩, hge⟩
  exact ⟨by simp [decode, hl], by simp [decode, hu], hle, hge⟩

end ZeroFreeFFT.Binary64
