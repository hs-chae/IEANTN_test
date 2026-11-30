/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ThetaBlockChain

/-! Small kernel arithmetic obligations for the fixed adaptive grid. The grid
producer is untrusted. Numerical acceptance supplies only these obligations;
source-first count, moment and logarithm providers are connected separately. -/
namespace ButheRepair.BlockChain
open Real
set_option maxHeartbeats 0

def rightUnits (b L : ℕ) : ℕ := (1000000000*b-L+9999)/10000
def lowerUnits (a U : ℕ) : ℕ := (1000000000*a-U)/1000000

theorem right_budget {b L : ℕ}
    (square : (rightUnits b L)^2 ≤ 195000^2*b) :
    (b : ℝ) - (L : ℝ)/1000000000 ≤ (39/20 : ℝ)*sqrt b := by
  let u := rightUnits b L
  have residue := Nat.mod_lt (1000000000*b-L+9999) (by omega : 0 < 10000)
  have quotient := Nat.mod_add_div (1000000000*b-L+9999) 10000
  have ceiling : 1000000000*b ≤ L+10000*u := by
    dsimp [u, rightUnits]
    omega
  have casted : (u : ℝ)^2 ≤ (195000 : ℝ)^2*(b : ℝ) := by exact_mod_cast square
  have normalized : (u : ℝ) ≤ (195000 : ℝ)*sqrt b := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg b)]
    exact casted
  have ceilingR : (1000000000 : ℝ)*b ≤ (L : ℝ)+10000*(u : ℝ) := by
    exact_mod_cast ceiling
  linarith only [normalized, ceilingR]

theorem lower_budget {a b U : ℕ} (sign : U ≤ 1000000000*a)
    (square : 2500*b ≤ (lowerUnits a U)^2) :
    (1/20 : ℝ)*sqrt b ≤ (a : ℝ)-(U : ℝ)/1000000000 := by
  let u := lowerUnits a U
  have floor : u*1000000 ≤ 1000000000*a-U := Nat.div_mul_le_self _ _
  have casted : (2500 : ℝ)*b ≤ (u : ℝ)^2 := by exact_mod_cast square
  have normalized : (50 : ℝ)*sqrt b ≤ (u : ℝ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg b)]
    norm_num
    exact casted
  have floorR : (u : ℝ)*1000000 ≤ (1000000000 : ℝ)*a-U := by
    have h := (show ((u*1000000 : ℕ) : ℝ) ≤ ((1000000000*a-U : ℕ) : ℝ)
      by exact_mod_cast floor)
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub sign] using h
  linarith only [normalized, floorR]

/-- Both updates and both all-real budgets are checked with exact integers. -/
def numeric (a b k m A B L U L' U' : ℕ) : Bool := decide
  (A ≤ B ∧ L' = L + LogChord.lowerWord a b k m A B ∧
    U' = U + LogChord.upperWord a k m (A+1536) ∧
    (rightUnits b L)^2 ≤ 195000^2*b ∧
    U' ≤ 1000000000*a ∧ 2500*b ≤ (lowerUnits a U')^2)

/-- A segment transports endpoint enclosures and covers every real argument,
including both endpoints. Adjacent segments may safely overlap at their join. -/
structure Segment (a b L U L' U' : ℕ) : Prop where
  advance : PrefixBand a L U → PrefixBand b L' U'
  cover : PrefixBand a L U → ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) →
    (1/20 : ℝ)*sqrt x ≤ x-Chebyshev.theta x ∧
      x-Chebyshev.theta x ≤ (39/20 : ℝ)*sqrt x

theorem checked_step {a b k m A B L U L' U' : ℕ}
    (ha : 0 < a) (hab : a < b)
    (count : PackedMoments.trueCount (a+1) (b-a) = k)
    (moment : PackedMoments.trueMoment (a+1) (b-a) = m)
    (hA : (A : ℝ)/1000000000 ≤ log a)
    (hB : (B : ℝ)/1000000000 ≤ log b)
    (hU : log a ≤ ((A+1536 : ℕ) : ℝ)/1000000000)
    (good : numeric a b k m A B L U L' U' = true) : Segment a b L U L' U' := by
  simp only [numeric, decide_eq_true_eq] at good
  rcases good with ⟨hAB, nextL, nextU, squareR, signL, squareL⟩
  have advance := update_band ha hab count moment hAB hA hB hU
    (L := L) (U := U) (L' := L') (U' := U')
  refine ⟨fun old => advance old nextL nextU, ?_⟩
  intro old x hx hX
  have new := advance old nextL nextU
  exact ⟨real_lower (by norm_num) new.2 (lower_budget signL squareL) hx hX,
    real_upper ha hab.le old.1 (right_budget squareR) hx hX⟩

theorem Segment.trans {a b c L U M V L' U' : ℕ}
    (first : Segment a b L U M V) (second : Segment b c M V L' U') :
    Segment a c L U L' U' := by
  refine ⟨fun old => second.advance (first.advance old), ?_⟩
  intro old x hx hX
  by_cases before : x ≤ (b : ℝ)
  · exact first.cover old x hx before
  · exact second.cover (first.advance old) x (le_of_not_ge before) hX

#print axioms right_budget
#print axioms lower_budget
#print axioms checked_step
#print axioms Segment.trans
end ButheRepair.BlockChain
