/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import AxlerPrimeInterval
import ThetaGlobal
set_option autoImplicit false
namespace ButheRepair.AxlerPrimeInterval
open Real

/-- Actual repaired-network composition. The three named literature inputs remain
explicit; theta≤id is supplied by the source-first finite computation joined to
true published psi inputs, rather than assumed as an additional premise. -/
theorem actual_prime_in_interval (finitePsi : ButheNumerics.v1.eq_6_2)
    (globalPsi : Buthe.v1.theorem_2_psi) (table : Buthe.v1.table_1_interval_bounds)
    {x : Real} (hx : 22560200000≤x) (hX : x≤(10 : Real)^19) :
    ∃ p : Nat, Nat.Prime p ∧
      x-(3/20 : Real)*x/(log x)^3 < (p : Real) ∧ (p : Real)≤x :=
  prime_in_interval globalPsi table
    (fun _ => ButheRepair.Global.theta_le_self finitePsi globalPsi) hx hX

#print axioms actual_prime_in_interval
end ButheRepair.AxlerPrimeInterval
