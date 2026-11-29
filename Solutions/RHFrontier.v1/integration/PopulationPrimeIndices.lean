/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import PopulationSmall1423
import PrimeQuantiles

noncomputable section
open Real Set
namespace RHFrontier.PrimeIndices

/-- Generic strict adapter reused from RHOnePrimeEvolution PopulationFrontier,
with identical actual prime-set definition; no analytic input is added. -/
theorem quantile_open_of_card {x y : ℝ} (hx : 0 ≤ x) {m : ℕ}
    (hc : (m : ℝ) < ((QuarticWindow.primesBetween x y).card : ℝ)) :
    x < (Nat.nth Nat.Prime (Nat.primeCounting ⌊x⌋₊ + m) : ℝ) ∧
      (Nat.nth Nat.Prime (Nat.primeCounting ⌊x⌋₊ + m) : ℝ) < y := by
  classical
  let s := QuarticWindow.primesBetween x y
  have hcard : 0 < s.card := by
    have hm : (0 : ℝ) ≤ m := by positivity
    have hc' : (0 : ℝ) < (s.card : ℝ) := by dsimp [s]; linarith
    exact_mod_cast hc'
  have hs : s.Nonempty := Finset.card_pos.mp hcard
  let p := s.max' hs
  have hp : p ∈ s := Finset.max'_mem s hs
  have hxp : x < (p : ℝ) := (Finset.mem_filter.mp hp).2.1
  have hpy : (p : ℝ) < y := (Finset.mem_filter.mp hp).2.2
  let z : ℝ := ((p : ℝ) + y) / 2
  have hpz : (p : ℝ) < z := by dsimp [z]; linarith
  have hzy : z < y := by dsimp [z]; linarith
  have hxz : x ≤ z := (hxp.trans hpz).le
  have hsub : s ⊆ QuarticWindow.primesBetween x z := by
    intro q hq
    have hqp : q ≤ p := Finset.le_max' s q hq
    have hqz : (q : ℝ) < z :=
      (by exact_mod_cast hqp : (q : ℝ) ≤ (p : ℝ)).trans_lt hpz
    have hprime : q.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨Nat.le_floor hqz.le, hprime⟩, (Finset.mem_filter.mp hq).2.1, hqz⟩
  have hcount : (m : ℝ) < QuarticWindow.primeCounting z -
      QuarticWindow.primeCounting x := by
    have hle : (s.card : ℝ) ≤
        ((QuarticWindow.primesBetween x z).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact (hc.trans_le hle).trans_le
      (QuarticWindow.count_le_primeCounting_difference hx hxz)
  obtain ⟨hl, hu⟩ := RHContinuation.PrimeQuantiles.quantile_from_count hx hxz hcount
  exact ⟨hl, hu.trans_lt hzy⟩


/-- Earlier all-real short window for a whole contiguous block of primes. -/
theorem shifted_sqrt_block1423
    (hTheta : Buthe.v1.theorem_2_theta) (hThetaLower : Buthe.v1.theorem_2_theta_lower)
    (tail : PrimeInterval.v4.optimized_strict_family) {x : ℝ} (hx : 1423 ≤ x)
    {m : ℕ} (hm : (m : ℝ) ≤ sqrt x) :
    x < (Nat.nth Nat.Prime (Nat.primeCounting ⌊x⌋₊ + m) : ℝ) ∧
      (Nat.nth Nat.Prime (Nat.primeCounting ⌊x⌋₊ + m) : ℝ) <
        x + (343827 / 160000 : ℝ) * sqrt x * log x - (189 / 40 : ℝ) * sqrt x := by
  have h := RHFrontier.PNT.shifted_sqrt_population1423 hTheta hThetaLower tail hx
  apply quantile_open_of_card (by linarith only [hx])
  exact hm.trans_lt h

/-- Preserve the entire variable-width count in the earlier prime-index frontier. -/
theorem small_family_block1423
    (hTheta : Buthe.v1.theorem_2_theta) (hThetaLower : Buthe.v1.theorem_2_theta_lower)
    (tail : PrimeInterval.v4.optimized_strict_family)
    {c : ℝ} (hc : c ∈ Icc (103 / 100 : ℝ) 3) {x : ℝ} (hx : 1423 ≤ x)
    {m : ℕ} (hm : (m : ℝ) ≤ ((8 / 9 : ℝ) * c - 18203 / 20000 + (21 / 5 : ℝ) / log x) * sqrt x) :
    x < (Nat.nth Nat.Prime (Nat.primeCounting ⌊x⌋₊ + m) : ℝ) ∧
      (Nat.nth Nat.Prime (Nat.primeCounting ⌊x⌋₊ + m) : ℝ) < x + c * sqrt x * log x := by
  have h := RHFrontier.PNT.population_small1423_full hTheta hThetaLower tail hc hx
  apply quantile_open_of_card (by linarith only [hx])
  exact hm.trans_lt h

/-- The actual j-th successor prime, with zero-based p_n and no new growth premise. -/
theorem growing_rank1423
    (hTheta : Buthe.v1.theorem_2_theta) (hThetaLower : Buthe.v1.theorem_2_theta_lower)
    (tail : PrimeInterval.v4.optimized_strict_family) (n j : ℕ)
    (hp : 1423 ≤ (Nat.nth Nat.Prime n : ℝ)) (hj : 1 ≤ j)
    (hjmax : j ≤ ⌊sqrt (Nat.nth Nat.Prime n : ℝ)⌋₊ + 1) :
    (Nat.nth Nat.Prime n : ℝ) < (Nat.nth Nat.Prime (n + j) : ℝ) ∧
      (Nat.nth Nat.Prime (n + j) : ℝ) <
        (Nat.nth Nat.Prime n : ℝ) + (343827 / 160000 : ℝ) *
          sqrt (Nat.nth Nat.Prime n : ℝ) * log (Nat.nth Nat.Prime n : ℝ) -
            (189 / 40 : ℝ) * sqrt (Nat.nth Nat.Prime n : ℝ) := by
  have hmN : j - 1 ≤ ⌊sqrt (Nat.nth Nat.Prime n : ℝ)⌋₊ := by omega
  have hmR : ((j - 1 : ℕ) : ℝ) ≤ sqrt (Nat.nth Nat.Prime n : ℝ) :=
    (by exact_mod_cast hmN : ((j - 1 : ℕ) : ℝ) ≤
      (⌊sqrt (Nat.nth Nat.Prime n : ℝ)⌋₊ : ℝ)).trans
        (Nat.floor_le (sqrt_nonneg _))
  have h := shifted_sqrt_block1423 hTheta hThetaLower tail hp hmR
  simp only [Nat.floor_natCast, RHContinuation.PrimeQuantiles.count_at_nth] at h
  have hindex : n + 1 + (j - 1) = n + j := by omega
  simpa only [hindex] using h

end RHFrontier.PrimeIndices

#print axioms RHFrontier.PrimeIndices.quantile_open_of_card
#print axioms RHFrontier.PrimeIndices.shifted_sqrt_block1423
#print axioms RHFrontier.PrimeIndices.small_family_block1423
#print axioms RHFrontier.PrimeIndices.growing_rank1423
