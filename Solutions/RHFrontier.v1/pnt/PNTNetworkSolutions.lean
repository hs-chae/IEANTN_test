/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Nodes.RHPrimeCounting.v7.Conclusions
import IEANTN.Nodes.BellottiWongZeroCount.v2.Conclusions
import IEANTN.Nodes.GMPrimitiveLatest.v1.Conclusions
import SignedPiEnvelope
import SignedZeroStieltjes
import GMLatest

/-! Actual canonical-node consumers. No challenge/admitted proof is imported.
Published inputs remain theorem arguments; all newly derived nodes consume the
same actual observables and existing analytic assumptions as the parent proofs. -/
namespace RHFrontier.NetworkPNT

theorem pi_prime_power_lower (box : RHSmoothing.v3.box_psi) :
    RHPrimeCounting.v7.prime_power_lower := by
  intro L hL
  exact PNT.actual_prime_power_lower box hL

theorem pi_signed_Li (box : RHSmoothing.v3.box_psi)
    (comp : RHPrimeCounting.v5.compensation_profile)
    (feedback : RHPrimeCounting.v6.prime_power_feedback) : RHPrimeCounting.v7.signed_Li := by
  intro L hL
  exact PNT.actual_pi_signed box comp feedback hL

theorem pi_signed_interval (signed : RHPrimeCounting.v7.signed_Li) :
    RHPrimeCounting.v7.signed_interval := by
  intro A B hA hAB
  have atA := signed A hA
  have atB := signed B (hA.trans hAB)
  dsimp [RHPrimeCounting.v7.intervalLower]
  linarith only [atA.2, atB.1]

theorem pi_upper_improvement (box : RHSmoothing.v3.box_psi)
    (feedback : RHPrimeCounting.v6.prime_power_feedback) :
    RHPrimeCounting.v7.upper_improvement := by
  intro L hL
  have gain := PNT.signed_upper_gain_lower box feedback hL
  have positive := mul_pos (show (0 : ℝ) < 2 by norm_num) (PNT.squareLower_pos hL)
  exact sub_pos.mp (positive.trans_le gain)

theorem pi_interval_strict_gain (box : RHSmoothing.v3.box_psi)
    (feedback : RHPrimeCounting.v6.prime_power_feedback) :
    RHPrimeCounting.v7.interval_strict_gain := by
  intro A B hA _
  exact PNT.signed_interval_strict_gain box feedback hA

theorem pi_interval_improves (bound : RHPrimeCounting.v7.signed_interval)
    (gain : RHPrimeCounting.v7.interval_strict_gain) : RHPrimeCounting.v7.interval_improves := by
  intro A B hA hAB
  have lower := bound A B hA hAB
  have strict := gain A B hA hAB
  linarith only [lower, strict]

theorem pi_upper_actual_consumer (signed : RHPrimeCounting.v7.signed_Li)
    (gain : RHPrimeCounting.v7.upper_improvement) : RHPrimeCounting.v7.upper_actual_consumer := by
  intro L hL
  exact ⟨(signed L hL).2, gain L hL⟩

theorem bw_signed_envelope (hRosser : ZeroCount.v1.rvm_error_bound)
    (hFirst : BellottiWongZeroCount.v1.bound_first)
    (hSecond : BellottiWongZeroCount.v1.bound_second)
    (hCor : BellottiWongZeroCount.v2.corollary_1_3) :
    BellottiWongZeroCount.v2.signed_envelope := by
  intro T hT
  exact PNT.BWPortfolio.actual_signed_envelope hRosser hFirst hSecond hCor hT

theorem bw_corollary_strict_gain : BellottiWongZeroCount.v2.corollary_strict_gain := by
  intro L hL hL25
  exact PNT.BWPortfolio.corollary13_strict_gain hL hL25

theorem bw_weighted_zero (hRosser : ZeroCount.v1.rvm_error_bound)
    (hFirst : BellottiWongZeroCount.v1.bound_first)
    (hSecond : BellottiWongZeroCount.v1.bound_second)
    (hCor : BellottiWongZeroCount.v2.corollary_1_3) :
    BellottiWongZeroCount.v2.weighted_zero := by
  intro a b φ d ha hab hd hc hφa hφb
  exact PNT.BWPortfolio.actual_weighted_zero_upper hRosser hFirst hSecond hCor
    ha hab hd hc hφa hφb

theorem bw_weighted_budget_gain : BellottiWongZeroCount.v2.weighted_budget_gain := by
  intro a b φ d ha hab hb20 hb25 hc hφa hφb
  exact PNT.BWPortfolio.weighted_budget_strict_band ha hab hb20 hb25 hc hφa hφb

theorem bw_weighted_improves (bound : BellottiWongZeroCount.v2.weighted_zero)
    (gain : BellottiWongZeroCount.v2.weighted_budget_gain) :
    BellottiWongZeroCount.v2.weighted_improves := by
  intro a b φ d ha hab hb20 hb25 hd hc hφa hφb
  exact ⟨bound a b φ d ha hab hd hc hφa hφb.le,
    gain a b φ d ha hab hb20 hb25 hc hφa hφb⟩

theorem gm_primitive_identity : GMPrimitiveLatest.v1.primitive_identity := by
  intro x hx
  exact PNT.GMLatest.primitive_eq_integral hx

theorem gm_recovers_v4 (source : GMPrimitiveLatest.v1.primitive_bound) :
    GMPrimitiveLatest.v1.recovers_v4 := by
  exact PNT.GMLatest.latest_implies_v4 source

theorem gm_psi_upper (source : GMPrimitiveLatest.v1.primitive_bound)
    (rh : RH.v1.hypothesis) : GMPrimitiveLatest.v1.psi_upper := by
  intro x h hx hh
  exact PNT.GMLatest.actual_psi_upper source rh hx hh

theorem gm_primitive_gain : GMPrimitiveLatest.v1.primitive_gain := by
  intro x hx
  exact PNT.GMLatest.envelope_strict_gain hx

theorem gm_psi_transport_gain : GMPrimitiveLatest.v1.psi_transport_gain := by
  intro x h hx hh
  exact PNT.GMLatest.psi_budget_strict_gain hx hh

#print axioms pi_prime_power_lower
#print axioms pi_signed_Li
#print axioms pi_signed_interval
#print axioms pi_upper_improvement
#print axioms pi_interval_strict_gain
#print axioms pi_interval_improves
#print axioms pi_upper_actual_consumer
#print axioms bw_signed_envelope
#print axioms bw_corollary_strict_gain
#print axioms bw_weighted_zero
#print axioms bw_weighted_budget_gain
#print axioms bw_weighted_improves
#print axioms gm_primitive_identity
#print axioms gm_recovers_v4
#print axioms gm_psi_upper
#print axioms gm_primitive_gain
#print axioms gm_psi_transport_gain

end RHFrontier.NetworkPNT
