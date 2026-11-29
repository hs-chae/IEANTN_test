/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import IEANTN.Vocabulary.PrimeWindows

noncomputable section
open Real BigOperators
namespace IEANTN.CubePrimePockets

def openPrimes (a b : ℝ) : Finset ℕ :=
  ((⌊b⌋₊ : ℕ).primesLE).filter (fun p => a < (p : ℝ) ∧ (p : ℝ) < b)
def pairSum (pq : ℕ × ℕ) : ℕ := pq.1 + pq.2
def edgeSums (L R : Finset ℕ) : Finset ℕ := (L.product R).image pairSum
def edgeReps (L R : Finset ℕ) (s : ℕ) : ℕ :=
  ((L.product R).filter fun pq => pairSum pq = s).card

/-- The original C27 Fap width, q=49/500; no new numerical input. -/
def width (t : ℝ) : ℝ :=
  (3909 / 5000 + 2 * (173 / 250) * (49 / 500) -
    2 * (((3909 / 5000) * log (t / 3) + 82 / 100) / t)) / (574071 / 625000)

def left (n : ℕ) : ℝ := (n : ℝ) ^ 3
def right (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ 3
def reach (x : ℝ) : ℝ := width (log x) * sqrt x * log x
def leftPrimes (n : ℕ) : Finset ℕ :=
  openPrimes (left n) (left n + reach (left n))
def rightPrimes (n : ℕ) : Finset ℕ :=
  openPrimes (right n - reach (right n)) (right n)
def represented (n : ℕ) : Finset ℕ :=
  edgeSums (leftPrimes n) (rightPrimes n)
/-- Ordered left-pocket × right-pocket pairs, never reversed pairs. -/
def multiplicity (n s : ℕ) : ℕ :=
  edgeReps (leftPrimes n) (rightPrimes n) s

end IEANTN.CubePrimePockets
