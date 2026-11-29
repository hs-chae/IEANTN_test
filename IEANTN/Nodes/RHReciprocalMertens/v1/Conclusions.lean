/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research
-/
import IEANTN.Nodes.BFKNWReciprocal.v1.Conclusions
import IEANTN.Nodes.LeeNosalRHTheta.v1.Conclusions
import IEANTN.Nodes.MertensRH.v1.Conclusions
import IEANTN.Nodes.FiniteThetaSafe.v1.Conclusions
namespace RHReciprocalMertens.v1
open Real IEANTN.ReciprocalMertens
/-- Actual reciprocal-prime sum, not the log-weighted CA/A observable. -/
def bound : Prop := ∀ x : ℝ, exp 35 ≤ x →
  |lambda x - log (log x) - mertensConstant| ≤ curve (log (log x)) x
/-- Complete refined-Schoenfeld+sharp-m2 and directLNCor1.3 comparisons.
No additional m2 numerical premise is used by the improved consumer. -/
def strict_portfolio : Prop := ∀ x : ℝ, exp 35 ≤ x →
  curve (log (log x)) x < min (paperCurve x) (3 * log x / (8 * π * sqrt x))
/-- Exact positive gain over the sharper m2=.0014591 paper-method benchmark. -/
def exact_paper_gain : Prop := ∀ x : ℝ, exp 35 ≤ x →
  paperCurve x - curve (log (log x)) x = paperGain x ∧ 0 < paperGain x
/-- The proved new curve is genuinely consumed by the actual observable. -/
def actual_improves : Prop := ∀ x : ℝ, exp 35 ≤ x →
  |lambda x - log (log x) - mertensConstant| ≤ curve (log (log x)) x ∧
    curve (log (log x)) x < min (paperCurve x) (3 * log x / (8 * π * sqrt x))

/-- Finite branch consumes the shared derived theta node, not direct psi/Table1
arguments and not the false all-real1.95 input or unproved integer restriction. -/
def finite_bound : Prop := ∀ x : ℝ, (10 : ℝ)^10 ≤ x → x ≤ (10 : ℝ)^19 →
  |lambda x-log (log x)-mertensConstant| ≤ finiteCurve x
/-- Complete same-remainder finite curve is smaller than the global LN curve.
This is not a strongest-published finite-table dominance claim. -/
def finite_strict : Prop := ∀ x : ℝ, (10 : ℝ)^10 ≤ x →
  finiteCurve x < curve (log (log x)) x
/-- A clean, deliberately unoptimized factor-three enclosure comparison against
LNCor1.3. Its leading method improvement comes from BFKNW, not solely LNtheta. -/
def unit_bound : Prop := ∀ x : ℝ, exp 256 ≤ x →
  |lambda x-log (log x)-mertensConstant| < log x / (8 * π * sqrt x)

/-- The actual bound uses the full published theta domain; e35 is needed only
for the separate strict portfolio comparisons, not validity of this curve. -/
def bound_from2657 : Prop := ∀ x : ℝ, 2657 ≤ x →
  |lambda x-log (log x)-mertensConstant| ≤ curve (log (log x)) x

end RHReciprocalMertens.v1
