/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research
-/
import ReciprocalMertensConsumers
noncomputable section
namespace RHFrontier.ReciprocalMertens
open Real
/-- Validity uses the full literal LN theta domain. The e35 threshold belongs
to the separate strict-comparison proof and does not restrict this bound. -/
theorem actual_bound_from2657 (h15 : SourceBFKNW15) (h21 : SourceBFKNW21)
    (hLN : SourceLeeNosalTheta) (hRH : RiemannHypothesis) {x : ℝ}
    (hx : 2657 ≤ x) :
    |lambda x-log (log x)-mertensConstant| ≤ curve (log (log x)) x := by
  have h := from_theta h15 h21 hRH (by linarith only [hx]) (hLN hRH x hx)
  change |lambda x-log (log x)-mertensConstant| ≤ rawCurve (log (log x)) x at h
  rw [raw_curve_eq _ (by linarith only [hx])] at h
  exact h

#print axioms RHFrontier.ReciprocalMertens.actual_bound_from2657
end RHFrontier.ReciprocalMertens
