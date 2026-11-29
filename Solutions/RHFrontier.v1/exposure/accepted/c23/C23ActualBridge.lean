/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier independent review
-/
import C23RankBlock
import PopulationIntegerConsumers

set_option autoImplicit false
noncomputable section
open Real Set
namespace RHFrontier.C23Independent

def right (x : ℝ) : ℝ :=
  x + (343827 / 160000 : ℝ) * sqrt x * log x - (189 / 40 : ℝ) * sqrt x

theorem source_free_finite {x : ℝ} (hx : 153 ≤ x) (hy : x < 1423) :
    sqrt x < ((IEANTN.PrimeWindows.primesBetween x (right x)).card : ℝ) := by
  have h := RankBlock.small_from_153 hx hy
  change sqrt x < ((IEANTN.PrimeWindows.primesBetween x (RankBlock.upper x)).card : ℝ) at h
  have he : RankBlock.upper x = right x := by
    unfold RankBlock.upper RankBlock.c RankBlock.d right
    ring
  rwa [he] at h

theorem source_valid_shifted_153
    (hInteger : RHFrontier.PNT.IntegerThetaUpper)
    (hLower : Buthe.v1.theorem_2_theta_lower)
    (tail : PrimeInterval.v4.optimized_strict_family)
    {x : ℝ} (hx : 153 ≤ x) :
    sqrt x < ((IEANTN.PrimeWindows.primesBetween x (right x)).card : ℝ) := by
  by_cases h : x < 1423
  · exact source_free_finite hx h
  · exact RHFrontier.PNT.IntegerRepair.shifted_sqrt hInteger hLower tail (le_of_not_gt h)

theorem source_valid_block_153
    (hInteger : RHFrontier.PNT.IntegerThetaUpper)
    (hLower : Buthe.v1.theorem_2_theta_lower)
    (tail : PrimeInterval.v4.optimized_strict_family)
    {x : ℝ} (hx : 153 ≤ x) (m : ℕ) (hm : (m : ℝ) ≤ sqrt x) :
    x < (Nat.nth Nat.Prime (Nat.primeCounting ⌊x⌋₊ + m) : ℝ) ∧
      (Nat.nth Nat.Prime (Nat.primeCounting ⌊x⌋₊ + m) : ℝ) < right x := by
  have hc := source_valid_shifted_153 hInteger hLower tail hx
  have hm' : m < (IEANTN.PrimeWindows.primesBetween x (right x)).card := by
    exact_mod_cast hm.trans_lt hc
  exact ⟨RankBlock.start_lt_nth m,
    (RankBlock.nth_lt_iff (by linarith : 0 ≤ x) m).mpr hm'⟩

end RHFrontier.C23Independent
