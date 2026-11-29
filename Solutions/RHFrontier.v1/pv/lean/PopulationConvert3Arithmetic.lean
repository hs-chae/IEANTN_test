/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import Mathlib
set_option autoImplicit false
namespace RHFrontier.PopulationFFT.Convert3

def base : Nat := 1000000000
def wordLimit : Nat := 2^64
def sentinel : Nat := wordLimit - 1
def low (a b : Nat) : Nat := a + base * b
def high (c : Nat) : Nat := base^2 * c
def packed (a b c : Nat) : Nat := high c + low a b

/-- Projection of the guarded converter on its three low words. Higher words
are scanned separately in the actual C body. No desired output is stored. -/
def convert (a b c : Nat) : Nat :=
  if a ≥ base then sentinel else
  if b ≥ base then sentinel else
  if c > 18 then sentinel else
  if low a b > sentinel - high c then sentinel else high c + low a b

theorem low_lt (a b : Nat) (ha : a < base) (hb : b < base) :
    low a b < base^2 := by
  dsimp [low, base] at *
  omega

theorem guarded_arithmetic_safe (a b c : Nat)
    (ha : a < base) (hb : b < base) (hc : c ≤ 18) :
    low a b < wordLimit ∧ high c < wordLimit ∧ sentinel - high c < wordLimit ∧
      (low a b ≤ sentinel - high c → packed a b c < wordLimit) := by
  dsimp [low, high, packed, base, wordLimit, sentinel] at *
  omega

theorem convert_eq (a b c : Nat) (ha : a < base) (hb : b < base) :
    convert a b c = if packed a b c < wordLimit then packed a b c else sentinel := by
  unfold convert
  rw [if_neg (by omega : ¬a ≥ base), if_neg (by omega : ¬b ≥ base)]
  by_cases hc : c > 18
  · have hp : ¬packed a b c < wordLimit := by
      dsimp [packed, high, low, base, wordLimit] at *
      omega
    rw [if_pos hc, if_neg hp]
  · rw [if_neg hc]
    by_cases hg : low a b > sentinel - high c
    · have hp : ¬packed a b c < wordLimit := by
        dsimp [packed, high, low, base, wordLimit, sentinel] at *
        omega
      rw [if_pos hg, if_neg hp]
    · have hp : packed a b c < wordLimit := by
        dsimp [packed, high, low, base, wordLimit, sentinel] at *
        omega
      rw [if_neg hg, if_pos hp]
      rfl

#print axioms guarded_arithmetic_safe
#print axioms convert_eq
end RHFrontier.PopulationFFT.Convert3
