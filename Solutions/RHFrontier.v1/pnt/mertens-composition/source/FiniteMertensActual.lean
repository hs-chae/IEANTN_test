/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import CanonicalMertensNodes
import A04SafeCanonical

namespace RHFrontier.FiniteMertensActual

/-- Actual source-provider composition, separate from the generic safe-theta consumer.
The two original analytic contracts, RH, and the published psi/Table1 inputs remain
explicit hypotheses. No false all-real theta or unproved integer restriction is used. -/
theorem from_published_psi_table
    (hRH : RH.v1.hypothesis) (h15 : BFKNWReciprocal.v1.prop_15)
    (h21 : MertensRH.v1.bfknw21) (hPsi : Buthe.v1.theorem_2_psi)
    (hTable : Buthe.v1.table_1_interval_bounds) :
    RHReciprocalMertens.v1.finite_bound :=
  RHReciprocalMertens.v1.challenge_finite_bound hRH h15 h21
    (FiniteThetaSafe.v1.challenge_bounds hPsi hTable)

/-- The instantiated canonical bound is consumed by the actual reciprocal-prime sum. -/
theorem actual_reciprocal_sum
    (hRH : RH.v1.hypothesis) (h15 : BFKNWReciprocal.v1.prop_15)
    (h21 : MertensRH.v1.bfknw21) (hPsi : Buthe.v1.theorem_2_psi)
    (hTable : Buthe.v1.table_1_interval_bounds) {x : ℝ}
    (hx : (10 : ℝ) ^ 10 ≤ x) (hX : x ≤ (10 : ℝ) ^ 19) :
    |IEANTN.ReciprocalMertens.lambda x - Real.log (Real.log x) -
      IEANTN.ReciprocalMertens.mertensConstant| ≤
        IEANTN.ReciprocalMertens.finiteCurve x :=
  from_published_psi_table hRH h15 h21 hPsi hTable x hx hX

#print axioms RHFrontier.FiniteMertensActual.from_published_psi_table
#print axioms RHFrontier.FiniteMertensActual.actual_reciprocal_sum
end RHFrontier.FiniteMertensActual
