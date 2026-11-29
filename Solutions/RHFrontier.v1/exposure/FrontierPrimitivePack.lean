/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import FrontierMomentPack
import ExposureSourcePredicates
import ExposureSignedLog
import FapTaylorAnalyticTransfer
import FapFFTNorm
import PopulationFFTMath
import BPTZeroCount
import ThetaTransport
import IEANTN.Nodes.RHSmoothing.v3.Conclusions
import IEANTN.Nodes.RHPrimeCounting.v5.Conclusions
import IEANTN.Nodes.RHPrimeCounting.v6.Conclusions
import IEANTN.Nodes.PrimeInterval.v4.Conclusions
import IEANTN.Nodes.Buthe.v1.Conclusions
set_option autoImplicit false
noncomputable section
open Real MeasureTheory
namespace RHFrontier.Exposure.Primitives
open RH080Next.Explicit IEANTN.CMSFunctional

/-- Exact original fixed Fap input, not the new population witness. -/
abbrev fapNodes := RH080Next.FapPV.Data.affineNodes

/-- Canonical already-proved original node interface. This is quantified in
worker submissions, never an axiom. Independent final acceptance must apply
the actual existing fap_source_finite_caps proof under unchanged premises. -/
def OldFapScalars : Prop :=
  (999999999 / 1000000000 : ℝ) ≤ nodalF0 fapNodes 80 ∧
  nodalMassA0 fapNodes 80 ≤ 2 ∧ nodalV0 fapNodes ≤ 10 ∧
  nodalV1 fapNodes 80 ≤ (507714 / 125000 : ℝ) ∧
  nodalMu2Upper fapNodes 80 ≤ (30963 / 125000 : ℝ) ∧
  positiveLeak (affineSpectrum fapNodes 80) ≤ (20371547 / 1000000000 : ℝ) ∧
  nodalH fapNodes 80 ≤ (57139 / 500000 : ℝ) ∧
  ∀ v : ℝ, |affineSpectrum fapNodes 80 v| ≤ 1

/-- The exact existing BR input-scope envelope, with three distinct providers.
The m8/R2 sparse and flat witnesses are those same latter two branches. -/
def oldBREnvelope (α : ℝ) : ℝ := min
  ((851061745 / 1000000000 : ℝ) + (1505657839 / 1000000000 : ℝ) * α)
  (min ((944247 / 1000000 : ℝ) + (1163388 / 1000000 : ℝ) * α)
    ((9 / 8 : ℝ) + (16 / 15 : ℝ) * α))

/-- A source-backed existing node interface, not a new asserted truth.
The actual accepted old provider must discharge this in the final replay. -/
def OldBREnvelopeFact : Prop := ∀ α : ℝ, 0 ≤ α → GoodCoefficient α (oldBREnvelope α)

/-- Gaussian limiting coefficient; only positive-epsilon widths are supplied
as attained good coefficients. Its CMS source input is separate from BR. -/
def gaussianLeading (α : ℝ) : ℝ := (20582561296 / 24680948495 : ℝ) * (1 + 2 * α)

def GaussianEnvelopeFact : Prop := ∀ α : ℝ, 0 ≤ α → ∀ ε : ℝ, 0 < ε →
  GoodCoefficient α (gaussianLeading α + ε)

/-- Actual kernel-only original Fap FFT provider with its explicit BR identity. -/
theorem original_fap_norm (hBR : SourceBRFourierNormFive) :
    (∫ u : ℝ, |inverseCosine (affineSpectrum fapNodes 80) u|) ≤
      (7817960157900848 : ℝ) / 10000000000000000 :=
  RH080Next.Primal.FapFFTKernel.kernel_actual_norm hBR

/-- Actual kernel-only NEW fixed-input Fourier norm. No new source-first
population FFT theorem is supplied in this intervention. -/
theorem population_norm (hBR : SourceBRFourierNormFive) :
    (∫ u : ℝ, |inverseCosine (affineSpectrum RHFrontier.Population.Data.affineNodes 80) u|) ≤
      (1681335 / 1000000 : ℝ) :=
  RHFrontier.Population.FFTMath.kernel_actual_norm hBR

#print axioms original_fap_norm
#print axioms population_norm
end RHFrontier.Exposure.Primitives
