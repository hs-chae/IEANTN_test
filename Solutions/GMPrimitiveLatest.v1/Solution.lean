/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import PNTNetworkSolutions

noncomputable section

theorem GMPrimitiveLatest.v1.challenge_primitive_identity :
    GMPrimitiveLatest.v1.primitive_identity :=
  RHFrontier.NetworkPNT.gm_primitive_identity

theorem GMPrimitiveLatest.v1.challenge_recovers_v4 :
    GMPrimitiveLatest.v1.primitive_bound →
      GMPrimitiveLatest.v1.recovers_v4 :=
  RHFrontier.NetworkPNT.gm_recovers_v4

theorem GMPrimitiveLatest.v1.challenge_psi_upper :
    GMPrimitiveLatest.v1.primitive_bound →
      RH.v1.hypothesis →
      GMPrimitiveLatest.v1.psi_upper :=
  RHFrontier.NetworkPNT.gm_psi_upper

theorem GMPrimitiveLatest.v1.challenge_primitive_gain :
    GMPrimitiveLatest.v1.primitive_gain :=
  RHFrontier.NetworkPNT.gm_primitive_gain

theorem GMPrimitiveLatest.v1.challenge_psi_transport_gain :
    GMPrimitiveLatest.v1.psi_transport_gain :=
  RHFrontier.NetworkPNT.gm_psi_transport_gain

#print axioms GMPrimitiveLatest.v1.challenge_primitive_identity
#print axioms GMPrimitiveLatest.v1.challenge_recovers_v4
#print axioms GMPrimitiveLatest.v1.challenge_psi_upper
#print axioms GMPrimitiveLatest.v1.challenge_primitive_gain
#print axioms GMPrimitiveLatest.v1.challenge_psi_transport_gain
