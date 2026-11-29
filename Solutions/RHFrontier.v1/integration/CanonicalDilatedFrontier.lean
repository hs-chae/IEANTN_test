/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FapDilatedConsumers
import IEANTN.Nodes.FapSignedLogMoment.v2.Conclusions
import IEANTN.Nodes.FapFourierNorm.v2.Conclusions
import IEANTN.Nodes.RHFiniteAffineIntervals.v4.Conclusions
import IEANTN.Nodes.CMSExplicitInputs.v1.Conclusions
import IEANTN.Nodes.CMSZeroSummation.v1.Conclusions
import IEANTN.Nodes.BRFourierInput.v1.Conclusions
import IEANTN.Nodes.RH.v1.Conclusions

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
noncomputable section

/-- The norm is a real supporting input to the coupled signed-log node. -/
theorem FapSignedLogMoment.v2.challenge_signed_log_cap
    (hNorm : FapFourierNorm.v2.l1_bound) : FapSignedLogMoment.v2.signed_log_cap := by
  apply RHFrontier.NormCoupling.fap_source_dilated_signed_log_cap
  exact hNorm.trans (by norm_num)

namespace RHFiniteAffineIntervals.v4

theorem challenge_interval_08_full
    (hStrip : CMSExplicitInputs.v1.strip_regularity)
    (hGW : CMSExplicitInputs.v1.guinand_weil)
    (hDigamma : CMSExplicitInputs.v1.digamma_integral)
    (hEta : CMSExplicitInputs.v1.real_eta_integral)
    (hCount : CMSExplicitInputs.v1.zero_counting)
    (hPartial : CMSZeroSummation.v1.partial_summation)
    (hMV : CMSExplicitInputs.v1.montgomery_vaughan)
    (hGap : CMSExplicitInputs.v1.historical_finite_gap)
    (hNorm : FapFourierNorm.v2.l1_bound)
    (hSigned : FapSignedLogMoment.v2.signed_log_cap)
    (hRH : RH.v1.hypothesis) : interval_08_full :=
  RHFrontier.FapDilated.fap_dilated_08_full_of_norm
    hStrip hGW hDigamma hPartial hCount hEta hMV hRH hGap hNorm hSigned

theorem challenge_interval_074_full
    (hStrip : CMSExplicitInputs.v1.strip_regularity)
    (hGW : CMSExplicitInputs.v1.guinand_weil)
    (hDigamma : CMSExplicitInputs.v1.digamma_integral)
    (hEta : CMSExplicitInputs.v1.real_eta_integral)
    (hCount : CMSExplicitInputs.v1.zero_counting)
    (hPartial : CMSZeroSummation.v1.partial_summation)
    (hMV : CMSExplicitInputs.v1.montgomery_vaughan)
    (hGap : CMSExplicitInputs.v1.historical_finite_gap)
    (hNorm : FapFourierNorm.v2.l1_bound)
    (hSigned : FapSignedLogMoment.v2.signed_log_cap)
    (hRH : RH.v1.hypothesis) : interval_074_full :=
  RHFrontier.FapDilated.fap_dilated_074_full_of_norm
    hStrip hGW hDigamma hPartial hCount hEta hMV hRH hGap hNorm hSigned

theorem challenge_interval_075_full
    (hStrip : CMSExplicitInputs.v1.strip_regularity)
    (hGW : CMSExplicitInputs.v1.guinand_weil)
    (hDigamma : CMSExplicitInputs.v1.digamma_integral)
    (hEta : CMSExplicitInputs.v1.real_eta_integral)
    (hCount : CMSExplicitInputs.v1.zero_counting)
    (hPartial : CMSZeroSummation.v1.partial_summation)
    (hMV : CMSExplicitInputs.v1.montgomery_vaughan)
    (hGap : CMSExplicitInputs.v1.historical_finite_gap)
    (hNorm : FapFourierNorm.v2.l1_bound)
    (hSigned : FapSignedLogMoment.v2.signed_log_cap)
    (hRH : RH.v1.hypothesis) : interval_075_full :=
  RHFrontier.FapDilated.fap_dilated_075_full_of_norm
    hStrip hGW hDigamma hPartial hCount hEta hMV hRH hGap hNorm hSigned

theorem challenge_interval_0777_small : interval_0777_small :=
  RH080Next.FiniteGap.direct_small_0777

end RHFiniteAffineIntervals.v4

namespace RHFrontier.Network

theorem dilated_norm_from_source (hNormIdentity : BRFourierInput.v1.norm_identity) :
    FapFourierNorm.v2.l1_bound :=
  RH080Next.FFTPV.FapMain.source_first_actual_norm hNormIdentity

theorem dilated_zero_partial : CMSZeroSummation.v1.partial_summation :=
  RH080Next.Explicit.cms_zero_partial_summation_kernel

/-- Actual C norm and moment outputs flow through the two supporting nodes
into all three complete strict prime-interval theorems. -/
theorem source_first_dilated_slabs
    (hStrip : CMSExplicitInputs.v1.strip_regularity)
    (hGW : CMSExplicitInputs.v1.guinand_weil)
    (hDigamma : CMSExplicitInputs.v1.digamma_integral)
    (hEta : CMSExplicitInputs.v1.real_eta_integral)
    (hCount : CMSExplicitInputs.v1.zero_counting)
    (hMV : CMSExplicitInputs.v1.montgomery_vaughan)
    (hGap : CMSExplicitInputs.v1.historical_finite_gap)
    (hNormIdentity : BRFourierInput.v1.norm_identity)
    (hRH : RH.v1.hypothesis) :
    RHFiniteAffineIntervals.v4.interval_08_full ∧
      RHFiniteAffineIntervals.v4.interval_074_full ∧
        RHFiniteAffineIntervals.v4.interval_075_full :=
  let hNorm := dilated_norm_from_source hNormIdentity
  let hSigned := FapSignedLogMoment.v2.challenge_signed_log_cap hNorm
  ⟨RHFiniteAffineIntervals.v4.challenge_interval_08_full hStrip hGW hDigamma hEta
      hCount dilated_zero_partial hMV hGap hNorm hSigned hRH,
    RHFiniteAffineIntervals.v4.challenge_interval_074_full hStrip hGW hDigamma hEta
      hCount dilated_zero_partial hMV hGap hNorm hSigned hRH,
    RHFiniteAffineIntervals.v4.challenge_interval_075_full hStrip hGW hDigamma hEta
      hCount dilated_zero_partial hMV hGap hNorm hSigned hRH⟩

end RHFrontier.Network

#print axioms FapSignedLogMoment.v2.challenge_signed_log_cap
#print axioms RHFiniteAffineIntervals.v4.challenge_interval_08_full
#print axioms RHFiniteAffineIntervals.v4.challenge_interval_074_full
#print axioms RHFiniteAffineIntervals.v4.challenge_interval_075_full
#print axioms RHFiniteAffineIntervals.v4.challenge_interval_0777_small
#print axioms RHFrontier.Network.dilated_norm_from_source
#print axioms RHFrontier.Network.dilated_zero_partial
#print axioms RHFrontier.Network.source_first_dilated_slabs
