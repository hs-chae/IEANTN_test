/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN controlled exposure participant D13; source-refinement integration
-/
import D13Matched
import D13Weighted
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set MeasureTheory
open RH080Next.Explicit RHFrontier.Exposure.Primitives RHFrontier.Scalars
open IEANTN.CMSFunctional
namespace FixedFap

abbrev SW : ℝ := -(13648/10000)

macro "endpt" n:num r:term "," x:term : tactic => `(tactic|
  (have hl := log_lb $n $r $x 12 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ])
   norm_num at hl
   norm_num [explicitResidual, Kcap, D0, U, SW, explicitPenalty]
   linarith [hl]))

theorem strict_079722_exp180 (I : Inputs) (hg : HistoricalPrimeGaps)
    (x : ℝ) (hx : 4 ≤ x) (hb : x ≤ exp 180) : StrictWindow (39861/50000) x := by
  refine glue I hg (39861/50000) SW 175 180 (by norm_num) (by norm_num)
    (by norm_num) (signed_weighted I.scalars I.brNorm) ?_ ?_ ?_ ?_ x hx hb
  · endpt 2 (81783/100000), (837081/50000)
  · endpt 4 (24495/100000), (279027/4000)
  · endpt 4 (24495/100000), (279027/4000)
  · endpt 4 (27312/100000), (358749/5000)

theorem strict_0798_exp183 (I : Inputs) (hg : HistoricalPrimeGaps)
    (x : ℝ) (hx : 4 ≤ x) (hb : x ≤ exp 183) : StrictWindow (399/500) x := by
  refine glue I hg (399/500) SW 175 183 (by norm_num) (by norm_num)
    (by norm_num) (signed_weighted I.scalars I.brNorm) ?_ ?_ ?_ ?_ x hx hb
  · endpt 2 (81881/100000), (8379/500)
  · endpt 4 (24593/100000), (2793/40)
  · endpt 4 (24593/100000), (2793/40)
  · endpt 4 (29063/100000), (73017/1000)

theorem strict_0801_exp196 (I : Inputs) (hg : HistoricalPrimeGaps)
    (x : ℝ) (hx : 4 ≤ x) (hb : x ≤ exp 196) : StrictWindow (801/1000) x := by
  refine glue I hg (801/1000) SW 175 196 (by norm_num) (by norm_num)
    (by norm_num) (signed_weighted I.scalars I.brNorm) ?_ ?_ ?_ ?_ x hx hb
  · endpt 2 (82256/100000), (16821/1000)
  · endpt 4 (24968/100000), (5607/80)
  · endpt 4 (24968/100000), (5607/80)
  · endpt 4 (36301/100000), (39249/500)

theorem slab_08_margin (I : Inputs) (t : ℝ) (ht : t ∈ Icc (42:ℝ) 192) :
    (1/1000:ℝ) ≤ explicitResidual (4/5) D U (localConstant (4/5) J H SW 16 t) t := by
  have hd := fap_denominator_lower _ _ I.scalars.1 I.scalars.2.2.2.2.2.1
  have h (a b : ℝ) (ha : 42 ≤ a) (hab : t ∈ Icc a b)
      (h1 : (1/1000:ℝ) ≤ explicitResidual (4/5) D0 U (Kcap (4/5) SW a) a)
      (h2 : (1/1000:ℝ) ≤ explicitResidual (4/5) D0 U (Kcap (4/5) SW a) b) :
      (1/1000:ℝ) ≤ explicitResidual (4/5) D U (localConstant (4/5) J H SW 16 t) t := by
    apply (le_min h1 h2).trans
    apply (explicitResidual_slab_lower (4/5) D0 U (Kcap (4/5) SW a) a b t
      (by norm_num) (by norm_num) (by linarith) hab).trans
    exact residual_cap_mono _ _ _ _ _ _ _ (by norm_num) (by linarith [hab.1]) hd
      (cap_of_slab _ _ _ _ (by norm_num) ha hab.1 I.scalars)
  by_cases he : t ≤ 175
  · apply h 42 175 le_rfl ⟨ht.1,he⟩
    · endpt 2 (82131/100000), (84/5)
    · endpt 4 (24843/100000), 70
  · apply h 175 192 (by norm_num) ⟨(lt_of_not_ge he).le,ht.2⟩
    · endpt 4 (24843/100000), 70
    · endpt 4 (34114/100000), (384/5)

theorem central_08_lower (I : Inputs) (t : ℝ) (ht : t ∈ Icc (42:ℝ) 192) :
    (1/1000:ℝ) < centralPrimeSum fapNodes 80 (halfLogWidth (4/5) t) t := by
  have hR := slab_08_margin I t ht
  have hS := signed_weighted I.scalars I.brNorm
  have hD : 0 ≤ D := (by norm_num : 0 ≤ D0).trans
    (fap_denominator_lower _ _ I.scalars.1 I.scalars.2.2.2.2.2.1)
  obtain ⟨hF,hA,hV0,hV,hMu,hJ,hH,hW⟩ := I.scalars
  exact hR.trans_lt (local_central_lower I.brStrip I.cms I.digamma I.zero I.zcount I.eta I.mv I.rh
    fapNodes 80 80 (by decide) (by decide) len last (by rw [len]; decide)
    rad hA hV0 (hV.trans (by norm_num)) (hMu.trans (by norm_num)) 1 (by norm_num) (by norm_num) hW
    (4/5) t 16 U (by norm_num) (by norm_num) ht.1 (by norm_num) (by norm_num)
    (original_fap_norm I.brNorm) (by norm_num) SW hS hD)

theorem strict_08_exp192 (I : Inputs) (hg : HistoricalPrimeGaps)
    (x : ℝ) (hx : 4 ≤ x) (hb : x ≤ exp 192) : StrictWindow (4/5) x := by
  by_cases he : x ≤ exp 42
  · exact historical_end hg (4/5) x (by norm_num) hx he
  have hx0 : 0 < x := by linarith
  let t := log x
  have ht : t ∈ Icc (42:ℝ) 192 :=
    ⟨(le_log_iff_exp_le hx0).mpr (le_of_lt (lt_of_not_ge he)), (log_le_iff_le_exp hx0).mpr hb⟩
  have hr := central_08_lower I t ht
  have hd := (halfLogWidth_bounds (4/5) t (by norm_num) (by norm_num) ht.1).1
  obtain ⟨p,hp,hlo,hhi⟩ := strict_prime_of_central_lower fapNodes 80 _ t 1 _
    ht.1 hd.le (by norm_num) (by norm_num) I.scalars.2.2.2.2.2.2.2
    (by norm_num : (1/1000000:ℝ) ≤ 1/1000) hr.le
  rw [central_right_endpoint (4/5) t (by norm_num) ht.1] at hhi
  exact ⟨p,hp,by simpa only [t,exp_log hx0] using hlo,by simpa only [t,exp_log hx0] using hhi⟩

noncomputable def strictPrimes (a b : ℝ) : Finset ℕ := by
  classical
  exact (realPrimesIoc a b).filter (fun p => (p:ℝ) < b)

theorem mem_strictPrimes (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℕ) :
    p ∈ strictPrimes a b ↔ Nat.Prime p ∧ a < (p:ℝ) ∧ (p:ℝ) < b := by
  classical
  simp only [strictPrimes,Finset.mem_filter,mem_realPrimesIoc a b ha hb p]
  constructor
  · rintro ⟨⟨hp,h1,h2⟩,h3⟩
    exact ⟨hp,h1,h3⟩
  · rintro ⟨hp,h1,h2⟩
    exact ⟨⟨hp,h1,h2.le⟩,h2⟩

theorem closed_card_le_strict (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (realPrimesIoc a b).card ≤ (strictPrimes a b).card+1 := by
  classical
  have hs : realPrimesIoc a b ⊆ insert ⌊b⌋₊ (strictPrimes a b) := by
    intro p hp
    obtain ⟨hprime,hlo,hhi⟩ := (mem_realPrimesIoc a b ha hb p).mp hp
    rcases lt_or_eq_of_le hhi with hh | hh
    · exact Finset.mem_insert_of_mem ((mem_strictPrimes a b ha hb p).2 ⟨hprime,hlo,hh⟩)
    · rw [← hh,Nat.floor_natCast]
      exact Finset.mem_insert_self _ _
  exact (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)

def right08 (x : ℝ) : ℝ := x+(4/5)*sqrt x*log x

theorem strict_count_08 (I : Inputs) (x : ℝ) (hx : exp 42 ≤ x) (hx' : x ≤ exp 192) :
    sqrt x/(1000*log x)-1 < ((strictPrimes x (right08 x)).card:ℝ) := by
  have hx0 : 0 < x := (exp_pos _).trans_le hx
  let t := log x
  have ht : t ∈ Icc (42:ℝ) 192 :=
    ⟨(le_log_iff_exp_le hx0).mpr hx, (log_le_iff_le_exp hx0).mpr hx'⟩
  have ht0 : 0 < t := by linarith [ht.1]
  have hcd := central_08_lower I t ht
  have hcoef := centralPrimeSum_le_count fapNodes 80 (halfLogWidth (4/5) t) t 1
    (by linarith [ht.1]) (halfLogWidth_bounds (4/5) t (by norm_num) (by norm_num) ht.1).1.le
    (by norm_num) I.scalars.2.2.2.2.2.2.2
  have hnum := hcd.trans_le hcoef
  have hE : exp (t+2*halfLogWidth (4/5) t) = right08 x := by
    rw [central_right_endpoint (4/5) t (by norm_num) ht.1]
    simp [right08,t,exp_log hx0]
  have he : exp t = x := exp_log hx0
  rw [he,hE,one_mul] at hnum
  have hcard := closed_card_le_strict x (right08 x) hx0.le
    (hE ▸ (exp_pos _).le)
  have hcr : ((realPrimesIoc x (right08 x)).card:ℝ) ≤ ((strictPrimes x (right08 x)).card:ℝ)+1 := by
    exact_mod_cast hcard
  have hmul := mul_le_mul_of_nonneg_left hcr (by positivity : 0 ≤ t*exp (-t/2))
  have hf := hnum.trans_le hmul
  have hpos : 0 < t*exp (-t/2) := by positivity
  have hf' := (div_lt_iff₀ hpos).mpr (by simpa only [mul_comm (t*exp (-t/2))] using hf)
  have hEq : (1/1000:ℝ)/(t*exp (-t/2)) = sqrt x/(1000*log x) := by
    rw [show -t/2 = -(t/2) by ring,exp_neg,exp_half,he]
    change (1/1000:ℝ)/(log x*(sqrt x)⁻¹) = _
    field_simp [(sqrt_pos.mpr hx0).ne', ht0.ne']
  rw [hEq] at hf'
  linarith only [hf']

#print axioms strict_079722_exp180
#print axioms strict_0798_exp183
#print axioms strict_0801_exp196
#print axioms strict_08_exp192
#print axioms strict_count_08
end FixedFap
