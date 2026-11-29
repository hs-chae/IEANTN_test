/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import IEANTN.Nodes.RHPrimeCubePockets.v1.Conclusions
import IEANTN.Nodes.RHLocalGoldbach.v1.Conclusions
import IEANTN.Nodes.CMSExplicitInputs.v1.Conclusions
import PocketActualConsumers
import ExplicitCMSZeroKernel
import BRNormPoisson
import CubeGoldbachPure

set_option autoImplicit false
noncomputable section
open Real BigOperators

namespace RHPrimeCubePockets.v1

theorem challenge_pocket_count
    (hStrip : CMSExplicitInputs.v1.strip_regularity)
    (hGW : CMSExplicitInputs.v1.guinand_weil)
    (hDigamma : CMSExplicitInputs.v1.digamma_integral)
    (hEta : CMSExplicitInputs.v1.real_eta_integral)
    (hCount : CMSExplicitInputs.v1.zero_counting)
    (hMV : CMSExplicitInputs.v1.montgomery_vaughan)
    (hRH : RiemannHypothesis) : pocket_count := by
  intro n hn
  exact RHFrontier.C27Independent.actual_prime_end_collars hStrip hGW hDigamma
    RH080Next.Explicit.cms_zero_partial_summation_kernel hCount hEta hMV
    RHFrontier.BRNorm.prove_BR_norm hRH n hn

end RHPrimeCubePockets.v1

namespace RHLocalGoldbach.v1

theorem challenge_represented_profile (hPocket : RHPrimeCubePockets.v1.pocket_count) :
    represented_profile := by
  intro n hn
  let a : ℝ := (n : ℝ) ^ 3
  let b : ℝ := ((n : ℝ) + 1) ^ 3
  let Lw := IEANTN.CubePrimePockets.reach a
  let Rw := IEANTN.CubePrimePockets.reach b
  have ha : 2 ≤ a := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    dsimp [a]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn' 3]
  have collars := hPocket n hn
  change a + Lw < (a + b) / 2 ∧ (a + b) / 2 < b - Rw ∧
    (49 / 500 : ℝ) * sqrt a <
      ((IEANTN.CubePrimePockets.openPrimes a (a + Lw)).card : ℝ) ∧
    (49 / 500 : ℝ) * sqrt a <
      ((IEANTN.CubePrimePockets.openPrimes (b - Rw) b).card : ℝ) at collars
  obtain ⟨hlsep, hrsep, hL, hR⟩ := collars
  have hLpos : 0 < (IEANTN.CubePrimePockets.openPrimes a (a + Lw)).card := by
    have h := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 49 / 500)
      (sqrt_nonneg a)).trans_lt hL
    exact_mod_cast h
  have hRpos : 0 < (IEANTN.CubePrimePockets.openPrimes (b - Rw) b).card := by
    have h := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 49 / 500)
      (sqrt_nonneg a)).trans_lt hR
    exact_mod_cast h
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hLpos
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hRpos
  have hLp : a < (p : ℝ) ∧ (p : ℝ) < a + Lw := (Finset.mem_filter.mp hp).2
  have hRp : b - Rw < (r : ℝ) ∧ (r : ℝ) < b := (Finset.mem_filter.mp hr).2
  have geometry : a < a + Lw ∧ a + Lw < b - Rw ∧ b - Rw < b :=
    ⟨hLp.1.trans hLp.2, hlsep.trans hrsep, hRp.1.trans hRp.2⟩
  have result := RHFrontier.CubeGoldbach.prime_pocket_sumset ha (by norm_num : (0 : ℝ) < 49 / 500)
    geometry hL hR
  have hq : (2 : ℝ) * (49 / 500) = 49 / 250 := by norm_num
  have hq2 : ((49 / 500 : ℝ) ^ 2) = 2401 / 250000 := by norm_num
  simpa only [hq, hq2, IEANTN.CubePrimePockets.left,
    IEANTN.CubePrimePockets.right, IEANTN.CubePrimePockets.leftPrimes,
    IEANTN.CubePrimePockets.rightPrimes, IEANTN.CubePrimePockets.represented,
    IEANTN.CubePrimePockets.multiplicity] using result


theorem closed_represented_profile
    (hStrip : CMSExplicitInputs.v1.strip_regularity)
    (hGW : CMSExplicitInputs.v1.guinand_weil)
    (hDigamma : CMSExplicitInputs.v1.digamma_integral)
    (hEta : CMSExplicitInputs.v1.real_eta_integral)
    (hCount : CMSExplicitInputs.v1.zero_counting)
    (hMV : CMSExplicitInputs.v1.montgomery_vaughan)
    (hRH : RiemannHypothesis) : represented_profile := by
  exact challenge_represented_profile
    (RHPrimeCubePockets.v1.challenge_pocket_count hStrip hGW hDigamma hEta hCount hMV hRH)

end RHLocalGoldbach.v1
