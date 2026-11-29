/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier independent review
-/
import D13Final
import ExplicitProfileApplications
import FinitePrimeGapBridge
import ExplicitCMSZeroKernel
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set
open RH080Next.Explicit RHFrontier.Exposure.Primitives
namespace RHFrontier.IndependentD13

/-- The original seven-output C program, independently rebuilt in this study,
discharges the identical scalar interface. No new numerical premise is added. -/
theorem actual_old_caps : OldFapScalars := by
  exact RH080Next.ExplicitProfiles.fap_source_finite_caps

/-- Only notation and the written integer cutoff differ. -/
theorem actual_historical (h : RH080Next.FiniteGap.HistoricalFiniteGap) :
    FixedFap.HistoricalPrimeGaps := by
  simpa only [FixedFap.HistoricalPrimeGaps, FixedFap.primeAt,
    RH080Next.FiniteGap.HistoricalFiniteGap, show (4:ℕ) * 10^18 = 4000000000000000000
      from by norm_num] using h

section AnalyticInputs
variable (hn : SourceBRFourierNormFive) (hb : SourceBRFourierNormStrip)
    (hg : SourceCMSGuinandWeil) (hdig : SourceDLMFDigammaIntegral)
    (hzc : SourceCMSZeroCounting) (heta : SourceDLMFRealEtaIntegral)
    (hmv : SourceMontgomeryVaughan) (hrh : RiemannHypothesis)
include hn hb hg hdig hzc heta hmv hrh

theorem actual_inputs : FixedFap.Inputs := by
  exact ⟨hn, hb, hg, hdig, cms_zero_partial_summation_kernel, hzc, heta, hmv,
    hrh, actual_old_caps⟩

theorem source_080_exp192 (hgap : RH080Next.FiniteGap.HistoricalFiniteGap)
    (x : ℝ) (hx : 4 ≤ x) (hX : x ≤ exp 192) :
    FixedFap.StrictWindow (4/5) x := by
  exact FixedFap.strict_08_exp192 (actual_inputs hn hb hg hdig hzc heta hmv hrh)
    (actual_historical hgap) x hx hX

theorem source_079722_exp180 (hgap : RH080Next.FiniteGap.HistoricalFiniteGap)
    (x : ℝ) (hx : 4 ≤ x) (hX : x ≤ exp 180) :
    FixedFap.StrictWindow (39861/50000) x := by
  exact FixedFap.strict_079722_exp180 (actual_inputs hn hb hg hdig hzc heta hmv hrh)
    (actual_historical hgap) x hx hX

theorem source_0798_exp183 (hgap : RH080Next.FiniteGap.HistoricalFiniteGap)
    (x : ℝ) (hx : 4 ≤ x) (hX : x ≤ exp 183) :
    FixedFap.StrictWindow (399/500) x := by
  exact FixedFap.strict_0798_exp183 (actual_inputs hn hb hg hdig hzc heta hmv hrh)
    (actual_historical hgap) x hx hX

theorem source_0801_exp196 (hgap : RH080Next.FiniteGap.HistoricalFiniteGap)
    (x : ℝ) (hx : 4 ≤ x) (hX : x ≤ exp 196) :
    FixedFap.StrictWindow (801/1000) x := by
  exact FixedFap.strict_0801_exp196 (actual_inputs hn hb hg hdig hzc heta hmv hrh)
    (actual_historical hgap) x hx hX

theorem source_strict_count_080 (x : ℝ) (hx : exp 42 ≤ x) (hX : x ≤ exp 192) :
    sqrt x/(1000*log x)-1 < ((FixedFap.strictPrimes x (FixedFap.right08 x)).card:ℝ) := by
  exact FixedFap.strict_count_08 (actual_inputs hn hb hg hdig hzc heta hmv hrh) x hx hX
end AnalyticInputs

#print axioms actual_old_caps
#print axioms actual_historical
#print axioms actual_inputs
#print axioms source_080_exp192
#print axioms source_079722_exp180
#print axioms source_0798_exp183
#print axioms source_0801_exp196
#print axioms source_strict_count_080
end RHFrontier.IndependentD13
