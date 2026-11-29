/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Nodes.RHPrimeCounting.v1.Conclusions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Grenié–Molteni arXiv1312.4465v5, Theorem1.1, rational-field specialization,
PDFp3. The literal latest primitive bound remains a named published source input.
All other conclusions are original kernel derivations preserving ordinary RH.
The previousv4 bound is retained unchanged in RHPrimeCounting.v1. -/
namespace GMPrimitiveLatest.v1
open Real

noncomputable def envelope (x : ℝ) : ℝ :=
  (231 / 5000 : ℝ) * x * sqrt x + (919 / 500 : ℝ) * x

/-- The exact latest source statement over Q, not an axiom or a replay of its proof. -/
def primitive_bound : Prop := RH.v1.hypothesis →
  ∀ x : ℝ, 3 ≤ x → |RHPrimeCounting.v1.primitive x| ≤ envelope x

/-- The literal finite Mangoldt primitive equals the actual ψ integral. -/
def primitive_identity : Prop := ∀ x : ℝ, 0 ≤ x →
  RHPrimeCounting.v1.primitive x = ∫ t in (0 : ℝ)..x, Chebyshev.psi t - t

/-- Recovery of the old publishedv4 provider, with both obsolete terms retained there. -/
def recovers_v4 : Prop := RHPrimeCounting.v1.gm_source

/-- Actualψ finite-difference consumer, for every positive real step h. -/
def psi_upper : Prop := ∀ x h : ℝ, 3 ≤ x → 0 < h →
  Chebyshev.psi x - x ≤ h / 2 + (envelope (x + h) + envelope x) / h

/-- Strict pointwise primitive improvement, independently of RH/source validity. -/
def primitive_gain : Prop := ∀ x : ℝ, 3 ≤ x →
  (19851 / 10000 : ℝ) < RHPrimeCounting.v1.primitiveEnvelope x - envelope x

/-- The same fixed-step algorithm improves by more than3.9702/h. -/
def psi_transport_gain : Prop := ∀ x h : ℝ, 3 ≤ x → 0 < h →
  (39702 / 10000 : ℝ) / h <
    (h / 2 + (RHPrimeCounting.v1.primitiveEnvelope (x + h) +
      RHPrimeCounting.v1.primitiveEnvelope x) / h) -
        (h / 2 + (envelope (x + h) + envelope x) / h)

end GMPrimitiveLatest.v1
