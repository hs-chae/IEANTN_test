/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import C23ActualBridge
import IEANTN.Nodes.FinitePopulationAnchor.v1.Conclusions
import IEANTN.Nodes.PrimePopulationFrontier.v2.Conclusions
import IEANTN.Nodes.PrimePopulationFrontier.v3.Conclusions
import IEANTN.Nodes.RHPrimeIndexFrontier.v3.Conclusions
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
noncomputable section
open Real

theorem FinitePopulationAnchor.v1.challenge_finite153 : FinitePopulationAnchor.v1.finite153 :=
  fun _ hx hy => RHFrontier.C23Independent.source_free_finite hx hy

namespace PrimePopulationFrontier.v3
/-- The finite node and preceding repaired ray are actual proof inputs. -/
theorem challenge_shifted_sqrt153 (finite : FinitePopulationAnchor.v1.finite153)
    (late : PrimePopulationFrontier.v2.shifted_sqrt1423) : shifted_sqrt153 := by
  intro x hx
  by_cases h : 1423 ≤ x
  · exact late x h
  · exact finite x hx (lt_of_not_ge h)
end PrimePopulationFrontier.v3

namespace RHPrimeIndexFrontier.v3

theorem challenge_shifted_block153 (hWindow : PrimePopulationFrontier.v3.shifted_sqrt153) :
    shifted_block153 := by
  intro x hx m hm
  have hc := hWindow x hx
  have hm' : m < (IEANTN.PrimeWindows.primesBetween x
      (x+(343827/160000:ℝ)*sqrt x*log x-(189/40:ℝ)*sqrt x)).card := by
    exact_mod_cast hm.trans_lt hc
  exact ⟨RankBlock.start_lt_nth m,
    (RankBlock.nth_lt_iff (by linarith : 0 ≤ x) m).mpr hm'⟩

theorem challenge_growing_rank153 (hBlock : shifted_block153) : growing_rank153 := by
  intro n j hp hj hjmax
  have hmN : j - 1 ≤ ⌊sqrt (Nat.nth Nat.Prime n : ℝ)⌋₊ := by omega
  have hmR : ((j - 1 : ℕ) : ℝ) ≤ sqrt (Nat.nth Nat.Prime n : ℝ) :=
    (by exact_mod_cast hmN : ((j - 1 : ℕ) : ℝ) ≤
      (⌊sqrt (Nat.nth Nat.Prime n : ℝ)⌋₊ : ℝ)).trans
        (Nat.floor_le (sqrt_nonneg _))
  have h := hBlock _ hp (j - 1) hmR
  have hcount : Nat.primeCounting (Nat.nth Nat.Prime n) = n+1 := by
    simpa only [RankBlock.piN, RankBlock.p, Nat.floor_natCast] using RankBlock.piN_at_prime n
  simp only [Nat.floor_natCast, hcount] at h
  have hindex : n + 1 + (j - 1) = n + j := by omega
  simpa only [hindex] using h

end RHPrimeIndexFrontier.v3

namespace RHFrontier.Population153
/-- Explicit old mathematical inputs remain visible; no false all-real theta
source or new numerical premise is introduced by the finite-onset extension. -/
theorem actual_shifted153
    (hInteger : RHFrontier.PNT.IntegerThetaUpper)
    (hLower : Buthe.v1.theorem_2_theta_lower)
    (tail : PrimeInterval.v4.optimized_strict_family) :
    PrimePopulationFrontier.v3.shifted_sqrt153 :=
  PrimePopulationFrontier.v3.challenge_shifted_sqrt153
    FinitePopulationAnchor.v1.challenge_finite153
    (fun _ hx => RHFrontier.PNT.IntegerRepair.shifted_sqrt hInteger hLower tail hx)

theorem actual_block153
    (hInteger : RHFrontier.PNT.IntegerThetaUpper)
    (hLower : Buthe.v1.theorem_2_theta_lower)
    (tail : PrimeInterval.v4.optimized_strict_family) :
    RHPrimeIndexFrontier.v3.shifted_block153 :=
  RHPrimeIndexFrontier.v3.challenge_shifted_block153 (actual_shifted153 hInteger hLower tail)

theorem actual_growing153
    (hInteger : RHFrontier.PNT.IntegerThetaUpper)
    (hLower : Buthe.v1.theorem_2_theta_lower)
    (tail : PrimeInterval.v4.optimized_strict_family) :
    RHPrimeIndexFrontier.v3.growing_rank153 :=
  RHPrimeIndexFrontier.v3.challenge_growing_rank153 (actual_block153 hInteger hLower tail)
end RHFrontier.Population153

#print axioms FinitePopulationAnchor.v1.challenge_finite153
#print axioms PrimePopulationFrontier.v3.challenge_shifted_sqrt153
#print axioms RHPrimeIndexFrontier.v3.challenge_shifted_block153
#print axioms RHPrimeIndexFrontier.v3.challenge_growing_rank153
#print axioms RHFrontier.Population153.actual_shifted153
#print axioms RHFrontier.Population153.actual_block153
#print axioms RHFrontier.Population153.actual_growing153
