/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheAxlerBridge

/-! A concrete conditional prime-interval consumer of the repaired Axler step.
This does not improve Axler's published unconditional global theorem. Its
lower threshold and upper cutoff are exactly those proved by axler_piecewise.
The separate theta upper provider is explicit and its entire domain is checked.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ButheRepair.AxlerPrimeInterval
open Real

noncomputable def lowerEndpoint (x : Real) : Real :=
  x-(3/20 : Real)*x/(log x)^3

theorem endpoint_range {x : Real} (hx : 22560200000≤x) :
    1000≤lowerEndpoint x ∧ lowerEndpoint x≤x := by
  have positive : 0<x := by linarith only [hx]
  have logOne : 1≤log x := (le_log_iff_exp_le positive).2
    (exp_one_lt_three.le.trans (by linarith only [hx]))
  have cubeOne : 1≤(log x)^3 := one_le_pow₀ logOne
  have numeratorPositive : 0≤(3/20 : Real)*x := by positivity
  have errorNonnegative : 0≤(3/20 : Real)*x/(log x)^3 :=
    div_nonneg numeratorPositive (by positivity)
  have errorUpper := div_le_self numeratorPositive cubeOne
  unfold lowerEndpoint
  constructor <;> linarith only [hx,errorNonnegative,errorUpper]

/-- An increase in the actual complete theta prime sum has a prime witness. -/
theorem prime_of_theta_increase {a b : Real} (ha : 0≤a) (hab : a≤b)
    (increase : Chebyshev.theta a < Chebyshev.theta b) :
    ∃ p : Nat, Nat.Prime p ∧ a<(p : Real) ∧ (p : Real)≤b := by
  by_contra noPrime
  have allBefore (p : Nat) (prime : Nat.Prime p) (before : (p : Real)≤b) : (p : Real)≤a := by
    by_contra after
    exact noPrime ⟨p,prime,lt_of_not_ge after,before⟩
  have same : Nat.primesLE ⌊b⌋₊ = Nat.primesLE ⌊a⌋₊ := by
    ext p
    simp only [Nat.mem_primesLE]
    constructor
    · rintro ⟨bound,prime⟩
      have before : (p : Real)≤b :=
        (by exact_mod_cast bound : (p : Real)≤(⌊b⌋₊ : Real)).trans (Nat.floor_le (ha.trans hab))
      exact ⟨Nat.le_floor (allBefore p prime before),prime⟩
    · rintro ⟨bound,prime⟩
      exact ⟨bound.trans (Nat.floor_mono hab),prime⟩
  have equalTheta : Chebyshev.theta b=Chebyshev.theta a := by
    simp only [Chebyshev.theta_eq_sum_primesLE,same]
  exact (lt_irrefl _) (equalTheta ▸ increase)

/-- Explicit finite-domain consumer. The upper-theta premise will be supplied by
ThetaGlobal; no new numerical verification or literature hypothesis is hidden. -/
theorem prime_in_interval (global : Buthe.v1.theorem_2_psi)
    (table : Buthe.v1.table_1_interval_bounds)
    (thetaUpper : ∀ t : Real, 1000≤t → t≤(10 : Real)^19 → Chebyshev.theta t≤t)
    {x : Real} (hx : 22560200000≤x) (hX : x≤(10 : Real)^19) :
    ∃ p : Nat, Nat.Prime p ∧
      x-(3/20 : Real)*x/(log x)^3 < (p : Real) ∧ (p : Real)≤x := by
  have bounds := endpoint_range hx
  have lower := ButheRepair.Axler.axler_piecewise global table hx hX
  have upper := thetaUpper (lowerEndpoint x) bounds.1 (bounds.2.trans hX)
  have witness := prime_of_theta_increase (by linarith only [bounds.1] : 0≤lowerEndpoint x)
    bounds.2 (lt_of_le_of_lt upper lower)
  simpa only [lowerEndpoint] using witness

#print axioms endpoint_range
#print axioms prime_of_theta_increase
#print axioms prime_in_interval
end ButheRepair.AxlerPrimeInterval
