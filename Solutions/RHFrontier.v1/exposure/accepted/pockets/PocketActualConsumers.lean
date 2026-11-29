/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier independent review
-/
import PocketFapRank

set_option autoImplicit false
noncomputable section
open Real RH080Next.Explicit
namespace RHFrontier.C27Independent

/-- The original fixed Fap data and mesh80, not the separate W4 profile. -/
theorem original_fap_amplitude (v : ℝ) :
    |affineSpectrum RH080Next.FapPV.Data.affineNodes 80 v| ≤ (173 / 250 : ℝ) :=
  CubeCollars.fap_amplitude_sharp v

/-- No extra numerical scalar hypothesis remains. The seven original analytic
predicates, separate norm identity and RH retain their exact canonical types. -/
theorem source_late_cube_collars
    (hBR : SourceBRFourierNormStrip) (hCMS : SourceCMSGuinandWeil)
    (hDigamma : SourceDLMFDigammaIntegral)
    (hZero : SourceCMSZeroPartialSummationProofScheme)
    (hCount : SourceCMSZeroCounting) (hEta : SourceDLMFRealEtaIntegral)
    (hMV : SourceMontgomeryVaughan) (hNorm : SourceBRFourierNormFive)
    (hRH : RiemannHypothesis) (n : ℕ) (hn : 1202605 ≤ n) :
    CubeCollars.HasCollars n
      (CubeCollars.reach (CubeCollars.widthFR (49 / 500)) (CubeCollars.cube n))
      (CubeCollars.reach (CubeCollars.widthFR (49 / 500)) (CubeCollars.cube (n + 1)))
      (49 / 500) :=
  CubeCollars.enhanced_rank_cubes
    ⟨hRH, hBR, hNorm, hCMS, hDigamma, hZero, hCount, hEta, hMV⟩ n hn

/-- Expand the typed collar interface to actual strict prime counts and separation. -/
theorem actual_prime_end_collars
    (hBR : SourceBRFourierNormStrip) (hCMS : SourceCMSGuinandWeil)
    (hDigamma : SourceDLMFDigammaIntegral)
    (hZero : SourceCMSZeroPartialSummationProofScheme)
    (hCount : SourceCMSZeroCounting) (hEta : SourceDLMFRealEtaIntegral)
    (hMV : SourceMontgomeryVaughan) (hNorm : SourceBRFourierNormFive)
    (hRH : RiemannHypothesis) (n : ℕ) (hn : 1202605 ≤ n) :
    let a : ℝ := (n : ℝ) ^ 3
    let b : ℝ := ((n : ℝ) + 1) ^ 3
    let L := CubeCollars.reach (CubeCollars.widthFR (49 / 500)) a
    let R := CubeCollars.reach (CubeCollars.widthFR (49 / 500)) b
    a + L < (a + b) / 2 ∧ (a + b) / 2 < b - R ∧
      (49 / 500 : ℝ) * sqrt a <
        ((IEANTN.PrimeWindows.primesBetween a (a + L)).card : ℝ) ∧
      (49 / 500 : ℝ) * sqrt a <
        ((IEANTN.PrimeWindows.primesBetween (b - R) b).card : ℝ) :=
  by
    simpa only [CubeCollars.HasCollars, CubeCollars.middle, CubeCollars.cube,
      Nat.cast_add, Nat.cast_one] using
      source_late_cube_collars hBR hCMS hDigamma hZero hCount hEta hMV hNorm hRH n hn

end RHFrontier.C27Independent
