/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import D13SignedTransfer
import D13AmplitudeCount
import D13ActualConsumers
import FFTFapMainNumerics
import CanonicalBRNorm
import IEANTN.Nodes.FapSignedLogMoment.v3.Conclusions
import IEANTN.Nodes.FapFourierNorm.v2.Conclusions
import IEANTN.Nodes.RHFiniteAffineIntervals.v5.Conclusions
import IEANTN.Nodes.CMSExplicitInputs.v1.Conclusions
import IEANTN.Nodes.RH.v1.Conclusions
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
noncomputable section
open Real MeasureTheory

/-- The actual numerical norm is used inside the localized signed-log proof.
The205 sample estimates separately consume the independently specified source
syntax and modeled C live-buffer prefix; no hardcoded output premise is added. -/
theorem FapSignedLogMoment.v3.challenge_signed_log_cap
    (hNorm : FapFourierNorm.v2.l1_bound) : FapSignedLogMoment.v3.signed_log_cap :=
  RHFrontier.D13NormProvider.signed_of_norm RHFrontier.IndependentD13.actual_old_caps hNorm

namespace RHFrontier.LocalizedNetwork
section SixInputs
variable (hStrip : CMSExplicitInputs.v1.strip_regularity)
    (hGW : CMSExplicitInputs.v1.guinand_weil)
    (hDigamma : CMSExplicitInputs.v1.digamma_integral)
    (hEta : CMSExplicitInputs.v1.real_eta_integral)
    (hCount : CMSExplicitInputs.v1.zero_counting)
    (hMV : CMSExplicitInputs.v1.montgomery_vaughan)
    (hRH : RH.v1.hypothesis)
include hStrip hGW hDigamma hEta hCount hMV hRH

theorem actual_inputs : FixedFap.Inputs :=
  ⟨RHFrontier.BRNorm.prove_BR_norm, hStrip, hGW, hDigamma,
    RH080Next.Explicit.cms_zero_partial_summation_kernel, hCount, hEta, hMV,
    hRH, RHFrontier.IndependentD13.actual_old_caps⟩
end SixInputs
end RHFrontier.LocalizedNetwork

namespace RHFiniteAffineIntervals.v5
section SixInputs
variable (hStrip : CMSExplicitInputs.v1.strip_regularity)
    (hGW : CMSExplicitInputs.v1.guinand_weil)
    (hDigamma : CMSExplicitInputs.v1.digamma_integral)
    (hEta : CMSExplicitInputs.v1.real_eta_integral)
    (hCount : CMSExplicitInputs.v1.zero_counting)
    (hMV : CMSExplicitInputs.v1.montgomery_vaughan)
include hStrip hGW hDigamma hEta hCount hMV

theorem challenge_interval_08_full
    (hGap : CMSExplicitInputs.v1.historical_finite_gap)
    (hSigned : FapSignedLogMoment.v3.signed_log_cap)
    (hRH : RH.v1.hypothesis) : interval_08_full :=
  RHFrontier.D13Transfer.strict_08_exp192
    (RHFrontier.LocalizedNetwork.actual_inputs hStrip hGW hDigamma hEta hCount hMV hRH)
    hSigned (RHFrontier.IndependentD13.actual_historical hGap)

theorem challenge_interval_079722_full
    (hGap : CMSExplicitInputs.v1.historical_finite_gap)
    (hSigned : FapSignedLogMoment.v3.signed_log_cap)
    (hRH : RH.v1.hypothesis) : interval_079722_full :=
  RHFrontier.D13Transfer.strict_079722_exp180
    (RHFrontier.LocalizedNetwork.actual_inputs hStrip hGW hDigamma hEta hCount hMV hRH)
    hSigned (RHFrontier.IndependentD13.actual_historical hGap)

theorem challenge_interval_0798_full
    (hGap : CMSExplicitInputs.v1.historical_finite_gap)
    (hSigned : FapSignedLogMoment.v3.signed_log_cap)
    (hRH : RH.v1.hypothesis) : interval_0798_full :=
  RHFrontier.D13Transfer.strict_0798_exp183
    (RHFrontier.LocalizedNetwork.actual_inputs hStrip hGW hDigamma hEta hCount hMV hRH)
    hSigned (RHFrontier.IndependentD13.actual_historical hGap)

theorem challenge_interval_0801_full
    (hGap : CMSExplicitInputs.v1.historical_finite_gap)
    (hSigned : FapSignedLogMoment.v3.signed_log_cap)
    (hRH : RH.v1.hypothesis) : interval_0801_full :=
  RHFrontier.D13Transfer.strict_0801_exp196
    (RHFrontier.LocalizedNetwork.actual_inputs hStrip hGW hDigamma hEta hCount hMV hRH)
    hSigned (RHFrontier.IndependentD13.actual_historical hGap)

theorem challenge_strict_count_08
    (hSigned : FapSignedLogMoment.v3.signed_log_cap)
    (hRH : RH.v1.hypothesis) : strict_count_08 :=
  RHFrontier.D13Transfer.strict_count_08
    (RHFrontier.LocalizedNetwork.actual_inputs hStrip hGW hDigamma hEta hCount hMV hRH)
    hSigned

theorem challenge_strict_count_08_sharp
    (hSigned : FapSignedLogMoment.v3.signed_log_cap)
    (hRH : RH.v1.hypothesis) : strict_count_08_sharp :=
  RHFrontier.D13Amplitude.strict_count_0692
    (RHFrontier.LocalizedNetwork.actual_inputs hStrip hGW hDigamma hEta hCount hMV hRH)
    hSigned
end SixInputs
end RHFiniteAffineIntervals.v5

namespace RHFrontier.LocalizedNetwork
/-- Source-first norm, with the known BR norm identity now proved in Lean. -/
theorem source_norm : FapFourierNorm.v2.l1_bound :=
  RH080Next.FFTPV.FapMain.source_first_actual_norm RHFrontier.BRNorm.prove_BR_norm

theorem actual_source_signed : FapSignedLogMoment.v3.signed_log_cap :=
  FapSignedLogMoment.v3.challenge_signed_log_cap source_norm

/-- Both source programs, the localized numerical lemma and the explicit
analytic inputs are really consumed by the complete finite consumers. -/
theorem actual_source_finite_family
    (hStrip : CMSExplicitInputs.v1.strip_regularity)
    (hGW : CMSExplicitInputs.v1.guinand_weil)
    (hDigamma : CMSExplicitInputs.v1.digamma_integral)
    (hEta : CMSExplicitInputs.v1.real_eta_integral)
    (hCount : CMSExplicitInputs.v1.zero_counting)
    (hMV : CMSExplicitInputs.v1.montgomery_vaughan)
    (hGap : CMSExplicitInputs.v1.historical_finite_gap)
    (hRH : RH.v1.hypothesis) :
    RHFiniteAffineIntervals.v5.interval_08_full ∧
      RHFiniteAffineIntervals.v5.interval_079722_full ∧
      RHFiniteAffineIntervals.v5.interval_0798_full ∧
      RHFiniteAffineIntervals.v5.interval_0801_full ∧
      RHFiniteAffineIntervals.v5.strict_count_08 :=
  ⟨RHFiniteAffineIntervals.v5.challenge_interval_08_full hStrip hGW hDigamma hEta
      hCount hMV hGap actual_source_signed hRH,
    RHFiniteAffineIntervals.v5.challenge_interval_079722_full hStrip hGW hDigamma hEta
      hCount hMV hGap actual_source_signed hRH,
    RHFiniteAffineIntervals.v5.challenge_interval_0798_full hStrip hGW hDigamma hEta
      hCount hMV hGap actual_source_signed hRH,
    RHFiniteAffineIntervals.v5.challenge_interval_0801_full hStrip hGW hDigamma hEta
      hCount hMV hGap actual_source_signed hRH,
    RHFiniteAffineIntervals.v5.challenge_strict_count_08 hStrip hGW hDigamma hEta
      hCount hMV actual_source_signed hRH⟩

/-- The stronger strict count does not need a historical finite-gap premise. -/
theorem actual_source_sharp_count
    (hStrip : CMSExplicitInputs.v1.strip_regularity)
    (hGW : CMSExplicitInputs.v1.guinand_weil)
    (hDigamma : CMSExplicitInputs.v1.digamma_integral)
    (hEta : CMSExplicitInputs.v1.real_eta_integral)
    (hCount : CMSExplicitInputs.v1.zero_counting)
    (hMV : CMSExplicitInputs.v1.montgomery_vaughan)
    (hRH : RH.v1.hypothesis) : RHFiniteAffineIntervals.v5.strict_count_08_sharp :=
  RHFiniteAffineIntervals.v5.challenge_strict_count_08_sharp hStrip hGW hDigamma hEta
    hCount hMV actual_source_signed hRH
end RHFrontier.LocalizedNetwork

#print axioms FapSignedLogMoment.v3.challenge_signed_log_cap
#print axioms RHFrontier.LocalizedNetwork.actual_inputs
#print axioms RHFiniteAffineIntervals.v5.challenge_interval_08_full
#print axioms RHFiniteAffineIntervals.v5.challenge_interval_079722_full
#print axioms RHFiniteAffineIntervals.v5.challenge_interval_0798_full
#print axioms RHFiniteAffineIntervals.v5.challenge_interval_0801_full
#print axioms RHFiniteAffineIntervals.v5.challenge_strict_count_08
#print axioms RHFrontier.LocalizedNetwork.source_norm
#print axioms RHFrontier.LocalizedNetwork.actual_source_signed
#print axioms RHFrontier.LocalizedNetwork.actual_source_finite_family

#print axioms RHFiniteAffineIntervals.v5.challenge_strict_count_08_sharp
#print axioms RHFrontier.LocalizedNetwork.actual_source_sharp_count
