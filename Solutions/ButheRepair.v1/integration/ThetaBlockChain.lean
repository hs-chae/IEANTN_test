/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ThetaLogChord
import ThetaEventGeometry
import ButhePackedMomentDecode

/-! Mathematical consumption of verified prime counts and first moments.
All blocks are (a,b], including their right endpoint. No numerical word is
assumed to be a source-verified output in this generic mathematical module. -/
namespace ButheRepair.BlockChain
open Finset Real PackedMoments
set_option maxHeartbeats 0

def primeBlock (a b : ℕ) : Finset ℕ := (Ioc a b).filter Nat.Prime

theorem sum_shift_Ioc {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    {a b : ℕ} (hab : a ≤ b) :
    (∑ i ∈ range (b-a), f (a+1+i)) = ∑ p ∈ Ioc a b, f p := by
  apply sum_bij (fun i _ => a+1+i)
  · intro i hi
    have hi' := mem_range.mp hi
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ h
    omega
  · intro p hp
    have hp' := mem_Ioc.mp hp
    exact ⟨p-(a+1), mem_range.mpr (by omega), by omega⟩
  · intro i _
    rfl

theorem block_count {a b : ℕ} (hab : a ≤ b) :
    (primeBlock a b).card = trueCount (a+1) (b-a) := by
  unfold trueCount
  rw [sum_shift_Ioc (fun p : ℕ => if Nat.Prime p then 1 else 0) hab]
  simp [primeBlock, sum_filter]

theorem block_moment {a b : ℕ} (hab : a ≤ b) :
    (∑ p ∈ primeBlock a b, p) = trueMoment (a+1) (b-a) := by
  unfold trueMoment
  rw [sum_shift_Ioc (fun p : ℕ => if Nat.Prime p then p else 0) hab]
  simp only [primeBlock, sum_filter]

theorem primes_union {a b : ℕ} (hab : a ≤ b) :
    Nat.primesLE b = Nat.primesLE a ∪ primeBlock a b := by
  ext p
  simp only [Nat.mem_primesLE, mem_union, primeBlock, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨hp, prime⟩
    by_cases hpa : p ≤ a
    · exact Or.inl ⟨hpa, prime⟩
    · exact Or.inr ⟨⟨by omega, hp⟩, prime⟩
  · rintro (⟨hp, prime⟩ | ⟨⟨_, hp⟩, prime⟩)
    · exact ⟨hp.trans hab, prime⟩
    · exact ⟨hp, prime⟩

theorem primes_disjoint (a b : ℕ) : Disjoint (Nat.primesLE a) (primeBlock a b) := by
  apply disjoint_left.mpr
  intro p hp hq
  have hp' := (Nat.mem_primesLE.mp hp).1
  have hq' := (mem_Ioc.mp (mem_filter.mp hq).1).1
  omega

theorem theta_increment {a b : ℕ} (hab : a ≤ b) :
    Chebyshev.theta (b : ℝ) = Chebyshev.theta a +
      ∑ p ∈ primeBlock a b, log p := by
  simp only [Chebyshev.theta_eq_sum_primesLE_log]
  rw [primes_union hab, sum_union (primes_disjoint a b)]

theorem block_lower {a b k m A B : ℕ} (ha : 0 < a) (hab : a < b)
    (count : trueCount (a+1) (b-a) = k)
    (moment : trueMoment (a+1) (b-a) = m) (hAB : A ≤ B)
    (hA : (A : ℝ)/1000000000 ≤ log a)
    (hB : (B : ℝ)/1000000000 ≤ log b) :
    (LogChord.lowerWord a b k m A B : ℝ)/1000000000 ≤
      Chebyshev.theta b - Chebyshev.theta a := by
  have hlo := LogChord.lowerWord_sound (primeBlock a b) ha hab hAB
    (fun p hp => let h := mem_Ioc.mp (mem_filter.mp hp).1; ⟨h.1.le, h.2⟩) hA hB
  rw [block_count hab.le, block_moment hab.le, count, moment] at hlo
  rw [theta_increment hab.le]
  linarith only [hlo]

theorem block_upper {a b k m A : ℕ} (ha : 0 < a) (hab : a < b)
    (count : trueCount (a+1) (b-a) = k)
    (moment : trueMoment (a+1) (b-a) = m)
    (hA : log a ≤ (A : ℝ)/1000000000) :
    Chebyshev.theta b - Chebyshev.theta a ≤
      (LogChord.upperWord a k m A : ℝ)/1000000000 := by
  have hhi := LogChord.upperWord_sound (primeBlock a b) ha
    (fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1.le) hA
  rw [block_count hab.le, block_moment hab.le, count, moment] at hhi
  rw [theta_increment hab.le]
  linarith only [hhi]

def PrefixBand (n L U : ℕ) : Prop :=
  (L : ℝ)/1000000000 ≤ Chebyshev.theta n ∧
    Chebyshev.theta n ≤ (U : ℝ)/1000000000

theorem update_band {a b k m A B L U L' U' : ℕ}
    (ha : 0 < a) (hab : a < b)
    (count : trueCount (a+1) (b-a) = k)
    (moment : trueMoment (a+1) (b-a) = m) (hAB : A ≤ B)
    (hA : (A : ℝ)/1000000000 ≤ log a)
    (hB : (B : ℝ)/1000000000 ≤ log b)
    (hU : log a ≤ ((A+1536 : ℕ) : ℝ)/1000000000)
    (old : PrefixBand a L U)
    (nextL : L' = L + LogChord.lowerWord a b k m A B)
    (nextU : U' = U + LogChord.upperWord a k m (A+1536)) : PrefixBand b L' U' := by
  have hlo := block_lower ha hab count moment hAB hA hB
  have hhi := block_upper ha hab count moment hU
  rcases old with ⟨oldL, oldU⟩
  constructor
  · rw [nextL, Nat.cast_add]
    linarith only [oldL, hlo]
  · rw [nextU, Nat.cast_add]
    linarith only [oldU, hhi]

/-- The normalized deficit is bounded using the lower prefix at a. Primes
inside the block can only increase theta, so this covers every real point. -/
theorem real_upper {a b L : ℕ} {c x : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hL : (L : ℝ)/1000000000 ≤ Chebyshev.theta a)
    (budget : (b : ℝ) - (L : ℝ)/1000000000 ≤ c * sqrt b)
    (hx : (a : ℝ) ≤ x) (hX : x ≤ (b : ℝ)) :
    x - Chebyshev.theta x ≤ c * sqrt x := by
  have hx0 : 0 < x := (by exact_mod_cast ha : (0 : ℝ) < a).trans_le hx
  have hb := EventGeometry.upper_from_right hx0 hX
    (by positivity : (0 : ℝ) ≤ (L : ℝ)/1000000000) budget
  have ht := Chebyshev.theta_mono hx
  linarith only [hL, ht, hb]

/-- The upper prefix at b bounds theta throughout the block. The lower-error
budget is evaluated at a and sqrt(b), so no monotonicity of the deficit is used. -/
theorem real_lower {a b U : ℕ} {c x : ℝ} (hc : 0 ≤ c)
    (hU : Chebyshev.theta b ≤ (U : ℝ)/1000000000)
    (budget : c * sqrt b ≤ (a : ℝ) - (U : ℝ)/1000000000)
    (hx : (a : ℝ) ≤ x) (hX : x ≤ (b : ℝ)) :
    c * sqrt x ≤ x - Chebyshev.theta x := by
  have hs := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hX) hc
  have ht := Chebyshev.theta_mono hX
  linarith only [hx, ht, hU, hs, budget]

#print axioms block_count
#print axioms block_moment
#print axioms theta_increment
#print axioms block_lower
#print axioms block_upper
#print axioms update_band
#print axioms real_upper
#print axioms real_lower
end ButheRepair.BlockChain
