/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import CubeMeshDensity
import CubeMeshFinite

namespace CubeWindow
open Cert

theorem analytic_four (ho : PrimeInterval.v4.optimized_strict_family)
    {z : ℝ} (hz : Real.exp 8 ≤ z) : Four z := by
  have hlarge : 2980 < z := exp8_bounds.1.trans_le hz
  have hlog : Real.log ((z+1)^3) ≤ 3*z := by
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (show 0 < z+1 by linarith)]
  have hlog0 : 0 < Real.log ((z+1)^3) := Real.log_pos
    (one_lt_pow₀ (show 1 < z+1 by linarith) (by decide))
  have hratio : z ≤ ((z+1)^3-z^3)/Real.log ((z+1)^3) := by
    rw [le_div_iff₀ hlog0]
    have hm := mul_le_mul_of_nonneg_left hlog (show 0 ≤ z by linarith)
    nlinarith
  have h := cubic_mesh_density ho hz
  unfold Four
  have h4 : (4:ℝ) ≤ ↑(primes (z^3) ((z+1)^3)).card := by linarith
  exact_mod_cast h4

theorem four_iff (ho : PrimeInterval.v4.optimized_strict_family)
    {z : ℝ} (hz : 0 ≤ z) : Four z ↔ 7 < (z+1)^3 := by
  constructor
  · intro h
    by_contra! hb
    have hsub : primes (z^3) ((z+1)^3) ⊆ ({2,3,5} : Finset ℕ) := by
      intro p hp
      obtain ⟨hpp,_,hpb⟩ := mem_primes.1 hp
      have h7 : p < 7 := by exact_mod_cast (hpb.trans_le hb)
      have h2 := hpp.two_le
      interval_cases p <;> first | decide | exact (by decide : ¬ Nat.Prime _) hpp | contradiction
    have hcard := Finset.card_le_card hsub
    change _ ≤ 3 at hcard
    unfold Four at h
    omega
  · intro hb
    by_cases h1 : z < 1
    · have hsub : ({2,3,5,7} : Finset ℕ) ⊆ primes (z^3) ((z+1)^3) := by
        have hz1 : z^3 ≤ 1 := by exact pow_le_one₀ hz h1.le
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;>
          exact mem_primes.2 ⟨by decide, by norm_num; linarith, by norm_num; linarith⟩
      exact Finset.card_le_card hsub
    · by_cases hb' : z ≤ 2981
      · exact finite_four z (le_of_not_gt h1) hb'
      · exact analytic_four ho (exp8_bounds.2.le.trans (le_of_not_ge hb'))

end CubeWindow
#print axioms CubeWindow.analytic_four
#print axioms CubeWindow.four_iff
