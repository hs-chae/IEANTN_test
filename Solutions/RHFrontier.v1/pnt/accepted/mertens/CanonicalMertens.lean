/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research
-/
import MertensFinal
import MertensOnset
import MertensFiniteTransfer
import LeadingMertens
import IEANTN.Nodes.RHReciprocalMertens.v1.Conclusions
noncomputable section
namespace RHFrontier.CanonicalMertens
open Real

theorem source15_same : BFKNWReciprocal.v1.prop_15 = RHFrontier.ReciprocalMertens.SourceBFKNW15 := by rfl
theorem sourceLN_same : LeeNosalRHTheta.v1.theta_error = RHFrontier.ReciprocalMertens.SourceLeeNosalTheta := by rfl
theorem mass_same : MertensRH.v1.bfknw21 = RHFrontier.ReciprocalMertens.SourceBFKNW21 := by rfl

theorem actual (hRH : RH.v1.hypothesis) (h15 : BFKNWReciprocal.v1.prop_15)
    (h21 : MertensRH.v1.bfknw21) (hLN : LeeNosalRHTheta.v1.theta_error) :
    RHReciprocalMertens.v1.actual_improves := by
  intro x hx
  exact RHFrontier.ReciprocalMertens.actual_full_portfolio h15 h21 hLN hRH hx

theorem bound (hRH : RH.v1.hypothesis) (h15 : BFKNWReciprocal.v1.prop_15)
    (h21 : MertensRH.v1.bfknw21) (hLN : LeeNosalRHTheta.v1.theta_error) :
    RHReciprocalMertens.v1.bound := by
  intro x hx
  exact (actual hRH h15 h21 hLN x hx).1

theorem strict_portfolio : RHReciprocalMertens.v1.strict_portfolio := by
  intro x hx
  change RHFrontier.ReciprocalMertens.curve (log (log x)) x <
    min (RHFrontier.ReciprocalMertens.paperCurve x) (3 * log x / (8 * π * sqrt x))
  obtain ⟨hx0,hL⟩ := RHFrontier.ReciprocalMertens.onset hx
  have hp := RHFrontier.ReciprocalMertens.paper_gain_positive ((exp_pos 35).trans_le hx) hL
  rw [← RHFrontier.ReciprocalMertens.exact_paper_gain] at hp
  exact lt_min (by linarith only [hp]) (RHFrontier.ReciprocalMertens.below_direct_lee_nosal (by linarith) hL)

theorem exact_gain : RHReciprocalMertens.v1.exact_paper_gain := by
  intro x hx
  exact RHFrontier.ReciprocalMertens.exact_positive_paper_gain hx

theorem safe_theta_same : FiniteThetaSafe.v1.bounds =
    RHFrontier.ReciprocalMertens.SafeFinite.SafeThetaBounds := by
  rfl

theorem finite_bound (hRH : RH.v1.hypothesis) (h15 : BFKNWReciprocal.v1.prop_15)
    (h21 : MertensRH.v1.bfknw21) (hTheta : FiniteThetaSafe.v1.bounds) :
    RHReciprocalMertens.v1.finite_bound := by
  intro x hx hX
  exact RHFrontier.ReciprocalMertens.SafeFinite.actual_from_safe h15 h21 hTheta hRH hx hX

theorem finite_strict : RHReciprocalMertens.v1.finite_strict := by
  intro x hx
  exact RHFrontier.ReciprocalMertens.SafeFinite.finite_strictly_below_global hx

theorem unit_bound (hRH : RH.v1.hypothesis) (h15 : BFKNWReciprocal.v1.prop_15)
    (h21 : MertensRH.v1.bfknw21) (hLN : LeeNosalRHTheta.v1.theta_error) :
    RHReciprocalMertens.v1.unit_bound := by
  intro x hx
  exact RHFrontier.ReciprocalMertens.actual_unit_bound h15 h21 hLN hRH hx

theorem from2657 (hRH : RH.v1.hypothesis) (h15 : BFKNWReciprocal.v1.prop_15)
    (h21 : MertensRH.v1.bfknw21) (hLN : LeeNosalRHTheta.v1.theta_error) :
    RHReciprocalMertens.v1.bound_from2657 := by
  intro x hx
  exact RHFrontier.ReciprocalMertens.actual_bound_from2657 h15 h21 hLN hRH hx

#print axioms RHFrontier.CanonicalMertens.source15_same
#print axioms RHFrontier.CanonicalMertens.sourceLN_same
#print axioms RHFrontier.CanonicalMertens.mass_same
#print axioms RHFrontier.CanonicalMertens.actual
#print axioms RHFrontier.CanonicalMertens.bound
#print axioms RHFrontier.CanonicalMertens.strict_portfolio
#print axioms RHFrontier.CanonicalMertens.exact_gain

open Lean Meta Elab Command in
run_cmd do
  liftTermElabM do
    let checks : List (Name × Nat) := [
      (`RHFrontier.CanonicalMertens.actual, 4),
      (`RHFrontier.ReciprocalMertens.actual_full_portfolio, 4),
      (`RHFrontier.ReciprocalMertens.actual_improved, 4),
      (`RHFrontier.ReciprocalMertens.from_theta, 3),
      (`RHFrontier.ReciprocalMertens.cubic_mass_le, 1),
      (`RHFrontier.CanonicalMertens.finite_bound, 4),
      (`RHFrontier.ReciprocalMertens.SafeFinite.actual_from_safe, 4),
      (`RHFrontier.CanonicalMertens.from2657, 4),
      (`RHFrontier.ReciprocalMertens.actual_bound_from2657, 4)]
    for (name, count) in checks do
      let .thmInfo info ← getConstInfo name | throwError "Expected theorem {name}"
      lambdaTelescope info.value fun args body => do
        if args.size < count then throwError "Missing source parameters {name}"
        for i in [:count] do
          unless body.containsFVar (args[i]!).fvarId! do
            throwError "Unused proof parameter {name} at {i}"
        logInfo m!"DIRECT_SOURCE_HYPOTHESIS_EDGES {name} {count}"


#print axioms RHFrontier.CanonicalMertens.safe_theta_same
#print axioms RHFrontier.CanonicalMertens.finite_bound
#print axioms RHFrontier.CanonicalMertens.finite_strict
#print axioms RHFrontier.CanonicalMertens.unit_bound

#print axioms RHFrontier.CanonicalMertens.from2657
end RHFrontier.CanonicalMertens
