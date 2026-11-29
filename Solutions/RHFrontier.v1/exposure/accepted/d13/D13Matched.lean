/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN controlled exposure participant D13; source-refinement integration
-/
import D13Historical
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set MeasureTheory
namespace FixedFap
open RH080Next.Explicit RHFrontier.Exposure.Primitives

structure Inputs : Prop where
  brNorm : SourceBRFourierNormFive
  brStrip : SourceBRFourierNormStrip
  cms : SourceCMSGuinandWeil
  digamma : SourceDLMFDigammaIntegral
  zero : SourceCMSZeroPartialSummationProofScheme
  zcount : SourceCMSZeroCounting
  eta : SourceDLMFRealEtaIntegral
  mv : SourceMontgomeryVaughan
  rh : RiemannHypothesis
  scalars : OldFapScalars

def StrictWindow (c x : ℝ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ x < (p:ℝ) ∧ (p:ℝ) < x+c*sqrt x*log x

def SignedCap (S : ℝ) : Prop :=
  (∫ u : ℝ, |inverseCosine (affineSpectrum fapNodes 80) u| * log |u|) ≤ S

theorem glue (I : Inputs) (hg : HistoricalPrimeGaps)
    (c S a b : ℝ) (hc : 79/100 ≤ c) (hc1 : c ≤ 1)
    (ha : 42 ≤ a) (hs : SignedCap S)
    (r1 : (1/1000000:ℝ) ≤ explicitResidual c D0 U (Kcap c S 42) 42)
    (r2 : (1/1000000:ℝ) ≤ explicitResidual c D0 U (Kcap c S 42) a)
    (r3 : (1/1000000:ℝ) ≤ explicitResidual c D0 U (Kcap c S a) a)
    (r4 : (1/1000000:ℝ) ≤ explicitResidual c D0 U (Kcap c S a) b)
    (x : ℝ) (hx : 4 ≤ x) (hb : x ≤ exp b) :
    StrictWindow c x := by
  by_cases hlow : x ≤ exp 42
  · exact historical_end hg c x hc hx hlow
  have hx0 : 0 < x := by linarith
  have hlog42 : 42 ≤ log x := by
    exact (le_log_iff_exp_le hx0).mpr (le_of_lt (lt_of_not_ge hlow))
  have hlogb : log x ≤ b := (log_le_iff_le_exp hx0).mpr hb
  have core := apply_slab I.brNorm I.brStrip I.cms I.digamma I.zero I.zcount I.eta I.mv I.rh I.scalars
  have hh : StrictWindow c (exp (log x)) := by
    by_cases ht : log x ≤ a
    · exact core c S 42 a (log x) (by linarith) hc1 le_rfl ⟨hlog42,ht⟩ hs r1 r2
    · exact core c S a b (log x) (by linarith) hc1 ha ⟨le_of_lt (lt_of_not_ge ht),hlogb⟩ hs r3 r4
  simpa only [exp_log hx0] using hh

macro "endpoint" n:num r:term "," x:term : tactic => `(tactic|
  (have hl := log_lb $n $r $x 12 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ])
   norm_num at hl
   norm_num [explicitResidual, Kcap, D0, U, explicitPenalty]
   linarith [hl]))

theorem strict_08_exp181 (I : Inputs) (hg : HistoricalPrimeGaps)
    (x : ℝ) (hx : 4 ≤ x) (hb : x ≤ exp 181) : StrictWindow (4/5) x := by
  refine glue I hg (4/5) (-(2303/2000)) 175 181 (by norm_num) (by norm_num)
    (by norm_num) (signed_coarse I.scalars) ?_ ?_ ?_ ?_ x hx hb
  · endpoint 2 (8213/10000), (84/5)
  · endpoint 4 (2484/10000), 70
  · endpoint 4 (2484/10000), 70
  · endpoint 4 (28212/100000), (362/5)

theorem strict_0801_exp185 (I : Inputs) (hg : HistoricalPrimeGaps)
    (x : ℝ) (hx : 4 ≤ x) (hb : x ≤ exp 185) : StrictWindow (801/1000) x := by
  refine glue I hg (801/1000) (-(2303/2000)) 170 185 (by norm_num) (by norm_num)
    (by norm_num) (signed_coarse I.scalars) ?_ ?_ ?_ ?_ x hx hb
  · endpoint 2 (8225/10000), (16821/1000)
  · endpoint 4 (2206/10000), (13617/200)
  · endpoint 4 (2206/10000), (13617/200)
  · endpoint 4 (3052/10000), (29637/400)

#print axioms strict_08_exp181
#print axioms strict_0801_exp185
end FixedFap
