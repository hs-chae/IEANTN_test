/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Vocabulary.PrimeWindows
noncomputable section
open Real
namespace RHFiniteAffineIntervals.v5
/-- Both endpoints are strict; this is a finite real interval theorem. -/
def interval_08_full : Prop := ∀ x : ℝ, 4 ≤ x → x ≤ exp 192 →
  ∃ p : ℕ, Nat.Prime p ∧ x < (p:ℝ) ∧ (p:ℝ) < x+(4/5:ℝ)*sqrt x*log x

def interval_079722_full : Prop := ∀ x : ℝ, 4 ≤ x → x ≤ exp 180 →
  ∃ p : ℕ, Nat.Prime p ∧ x < (p:ℝ) ∧ (p:ℝ) < x+(39861/50000:ℝ)*sqrt x*log x

def interval_0798_full : Prop := ∀ x : ℝ, 4 ≤ x → x ≤ exp 183 →
  ∃ p : ℕ, Nat.Prime p ∧ x < (p:ℝ) ∧ (p:ℝ) < x+(399/500:ℝ)*sqrt x*log x

def interval_0801_full : Prop := ∀ x : ℝ, 4 ≤ x → x ≤ exp 196 →
  ∃ p : ℕ, Nat.Prime p ∧ x < (p:ℝ) ∧ (p:ℝ) < x+(801/1000:ℝ)*sqrt x*log x

/-- A finite explicit set with both prime endpoints open. -/
noncomputable def openPrimes (a b : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊).filter (fun p => (p:ℝ) < b)

def strict_count_08 : Prop := ∀ x : ℝ, exp 42 ≤ x → x ≤ exp 192 →
  sqrt x/(1000*log x)-1 <
    ((openPrimes x (x+(4/5:ℝ)*sqrt x*log x)).card:ℝ)
/-- Posthoc reuse of the checked m80 amplitude with the source-fed central margin. -/
def strict_count_08_sharp : Prop := ∀ x : ℝ, exp 42 ≤ x → x ≤ exp 192 →
  sqrt x/(692*log x)-1 <
    ((openPrimes x (x+(4/5:ℝ)*sqrt x*log x)).card:ℝ)
end RHFiniteAffineIntervals.v5
