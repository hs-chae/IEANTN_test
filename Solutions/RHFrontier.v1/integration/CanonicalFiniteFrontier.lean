/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FapTaylorInputConsumers
import FinitePsiSourceFinal
import IEANTN.Nodes.FapSignedLogMoment.v1.Conclusions
import IEANTN.Nodes.FapFourierNorm.v2.Conclusions
import IEANTN.Nodes.FinitePsiSource.v1.Conclusions
import IEANTN.Nodes.RHFiniteAffineIntervals.v3.Conclusions
import IEANTN.Nodes.CMSExplicitInputs.v1.Conclusions
import IEANTN.Nodes.CMSZeroSummation.v1.Conclusions
import IEANTN.Nodes.BRFourierInput.v1.Conclusions
import IEANTN.Nodes.RH.v1.Conclusions
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
noncomputable section

/-- The new graph's actual source-first numerical supporting result. -/
theorem FapSignedLogMoment.v1.challenge_signed_log_cap :
    FapSignedLogMoment.v1.signed_log_cap := by
  exact RHFrontier.SignedLog.fap_source_signed_log_cap

namespace FinitePsiSource.v1

theorem challenge_psi_08033 : psi_08033 := by
  intro x hx hX
  exact RHFrontier.FinitePsiEndpointPV.source_first_psi_08033 hx hX

/-- Consumes the new finite psi node rather than rechecking a theta table. -/
theorem challenge_theta_upper_08033 (hPsi : psi_08033) : theta_upper_08033 := by
  intro x hx hX
  exact (sub_le_sub_right (Chebyshev.theta_le_psi x) x).trans
    (abs_le.mp (hPsi x hx hX)).2

end FinitePsiSource.v1

namespace RHFiniteAffineIntervals.v3

/-- Both numerical supporting propositions are consumed as proof arguments. -/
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
    (hSigned : FapSignedLogMoment.v1.signed_log_cap)
    (hRH : RH.v1.hypothesis) : interval_08_full := by
  exact RHFrontier.FapTaylorInputs.fap_taylor_08_full_of_norm
    hStrip hGW hDigamma hPartial hCount hEta hMV hRH hGap hSigned hNorm

/-- Both numerical supporting propositions are consumed as proof arguments. -/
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
    (hSigned : FapSignedLogMoment.v1.signed_log_cap)
    (hRH : RH.v1.hypothesis) : interval_074_full := by
  exact RHFrontier.FapTaylorInputs.fap_taylor_074_full_of_norm
    hStrip hGW hDigamma hPartial hCount hEta hMV hRH hGap hSigned hNorm

/-- Both numerical supporting propositions are consumed as proof arguments. -/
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
    (hSigned : FapSignedLogMoment.v1.signed_log_cap)
    (hRH : RH.v1.hypothesis) : interval_075_full := by
  exact RHFrontier.FapTaylorInputs.fap_taylor_075_full_of_norm
    hStrip hGW hDigamma hPartial hCount hEta hMV hRH hGap hSigned hNorm

theorem challenge_interval_0777_small : interval_0777_small :=
  RH080Next.FiniteGap.direct_small_0777

end RHFiniteAffineIntervals.v3

namespace RHFrontier.Network

/-- The unchanged original C FFT main supplies the actual graph norm input. -/
theorem fap_norm_from_source (hNormIdentity : BRFourierInput.v1.norm_identity) :
    FapFourierNorm.v2.l1_bound :=
  RH080Next.FFTPV.FapMain.source_first_actual_norm hNormIdentity

/-- The generic zero-rule input is proved, rather than left as a new premise. -/
theorem zero_partial_kernel : CMSZeroSummation.v1.partial_summation :=
  RH080Next.Explicit.cms_zero_partial_summation_kernel

/-- Complete source-to-network composition for all three extended finite slabs.
The actual norm and new signed-log supporting nodes are both consumed. -/
theorem source_first_extended_slabs
    (hStrip : CMSExplicitInputs.v1.strip_regularity)
    (hGW : CMSExplicitInputs.v1.guinand_weil)
    (hDigamma : CMSExplicitInputs.v1.digamma_integral)
    (hEta : CMSExplicitInputs.v1.real_eta_integral)
    (hCount : CMSExplicitInputs.v1.zero_counting)
    (hMV : CMSExplicitInputs.v1.montgomery_vaughan)
    (hGap : CMSExplicitInputs.v1.historical_finite_gap)
    (hNormIdentity : BRFourierInput.v1.norm_identity)
    (hRH : RH.v1.hypothesis) :
    RHFiniteAffineIntervals.v3.interval_08_full ∧
      RHFiniteAffineIntervals.v3.interval_074_full ∧
        RHFiniteAffineIntervals.v3.interval_075_full :=
  ⟨RHFiniteAffineIntervals.v3.challenge_interval_08_full hStrip hGW hDigamma hEta
      hCount zero_partial_kernel hMV hGap (fap_norm_from_source hNormIdentity)
      FapSignedLogMoment.v1.challenge_signed_log_cap hRH,
    RHFiniteAffineIntervals.v3.challenge_interval_074_full hStrip hGW hDigamma hEta
      hCount zero_partial_kernel hMV hGap (fap_norm_from_source hNormIdentity)
      FapSignedLogMoment.v1.challenge_signed_log_cap hRH,
    RHFiniteAffineIntervals.v3.challenge_interval_075_full hStrip hGW hDigamma hEta
      hCount zero_partial_kernel hMV hGap (fap_norm_from_source hNormIdentity)
      FapSignedLogMoment.v1.challenge_signed_log_cap hRH⟩

/-- An unconditional downstream theta theorem consumes the finite C psi result. -/
theorem source_first_finite_theta : FinitePsiSource.v1.theta_upper_08033 :=
  FinitePsiSource.v1.challenge_theta_upper_08033 FinitePsiSource.v1.challenge_psi_08033

end RHFrontier.Network

#print axioms FapSignedLogMoment.v1.challenge_signed_log_cap
#print axioms FinitePsiSource.v1.challenge_psi_08033
#print axioms FinitePsiSource.v1.challenge_theta_upper_08033
#print axioms RHFiniteAffineIntervals.v3.challenge_interval_08_full
#print axioms RHFiniteAffineIntervals.v3.challenge_interval_074_full
#print axioms RHFiniteAffineIntervals.v3.challenge_interval_075_full
#print axioms RHFiniteAffineIntervals.v3.challenge_interval_0777_small
#print axioms RHFrontier.Network.fap_norm_from_source
#print axioms RHFrontier.Network.zero_partial_kernel
#print axioms RHFrontier.Network.source_first_extended_slabs
#print axioms RHFrontier.Network.source_first_finite_theta
