/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import PocketContours
import PocketFiniteCollars

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set IEANTN.PrimeWindows
open RH080Next.Explicit RHFrontier.Exposure.Primitives RH080.Estimates
namespace CubeCollars

def reach (f : ℝ → ℝ) (x : ℝ) : ℝ := f (log x)*sqrt x*log x

def HasCollars (n : ℕ) (L R q : ℝ) : Prop :=
  cube n + L < middle n ∧ middle n < cube (n+1) - R ∧
    q*sqrt (cube n) < ((primesBetween (cube n) (cube n+L)).card:ℝ) ∧
    q*sqrt (cube n) < ((primesBetween (cube (n+1)-R) (cube (n+1))).card:ℝ)

theorem log_at_least {a x : ℝ} (h : exp a ≤ x) : a ≤ log x := by
  have hx := (exp_pos a).trans_le h
  exact (le_log_iff_exp_le hx).mpr h

theorem one_le_of_exp {a x : ℝ} (ha : 0 ≤ a) (h : exp a ≤ x) : 1 ≤ x := by
  have he : (1:ℝ) ≤ exp a := by simpa only [exp_zero] using (exp_le_exp.mpr ha : exp 0 ≤ exp a)
  exact he.trans h

theorem reach_mono {a : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ}
    (hf : MonotoneOn f (Ici a)) (h0 : ∀ t, a ≤ t → 0 ≤ f t) :
    MonotoneOn (reach f) (Ici (exp a)) := by
  intro x hx y hy hxy
  have hx' : exp a ≤ x := hx
  have hy' : exp a ≤ y := hy
  have hx0 := (exp_pos a).trans_le hx'
  have hl := log_le_log hx0 hxy
  have hfx := h0 _ (log_at_least hx')
  have hfy := h0 _ (log_at_least hy')
  have hfx' := hf (mem_Ici.mpr (log_at_least hx')) (mem_Ici.mpr (log_at_least hy')) hl
  have hlog := log_nonneg (one_le_of_exp ha hy')
  unfold reach
  exact mul_le_mul (mul_le_mul hfx' (sqrt_le_sqrt hxy) (sqrt_nonneg _) hfy) hl
    (log_nonneg (one_le_of_exp ha hx')) (mul_nonneg hfy (sqrt_nonneg _))

theorem reach_le {a x : ℝ} (ha : 0 ≤ a) (hx : exp a ≤ x) {f : ℝ → ℝ}
    (hf : f (log x) ≤ (103/100:ℝ)) :
    reach f x ≤ (103/100:ℝ)*sqrt x*log x := by
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf (sqrt_nonneg _))
    (log_nonneg (one_le_of_exp ha hx))

theorem collars_of_forward {a : ℝ} {n : ℕ} (hn : 2981 ≤ n)
    (hbase : exp a ≤ cube n) {W : ℝ → ℝ} (hW : MonotoneOn W (Ici (exp a)))
    (hwn : 0 ≤ W (cube (n+1)))
    (hsize : W (cube (n+1)) ≤ (103/100:ℝ)*sqrt (cube (n+1))*log (cube (n+1)))
    (q : ℝ) (hq : 0 ≤ q)
    (hf : ∀ x, cube n ≤ x → x ≤ cube (n+1) →
      q*sqrt x < ((primesBetween x (x+W x)).card:ℝ)) :
    HasCollars n (W (cube n)) (W (cube (n+1))) q := by
  let l := cube n
  let r := cube (n+1)
  let x := r-W r
  have hlr : l ≤ r := cube_mono (by omega)
  have hxur : x ≤ r := sub_le_self _ hwn
  have hfit := analytic_in_half hn hsize
  have hlm : l < middle n := by
    have hlr' : l < r := cube_strictMono (by omega)
    unfold middle
    change l < (l+r)/2
    linarith
  have hxlo : l ≤ x := (hlm.trans hfit.2).le
  have hwr : W x ≤ W r :=
    hW (mem_Ici.mpr (hbase.trans hxlo)) (mem_Ici.mpr (hbase.trans hlr)) hxur
  have hwl : W l ≤ W r := hW (mem_Ici.mpr hbase) (mem_Ici.mpr (hbase.trans hlr)) hlr
  have hR : x+W x ≤ r := by unfold x; linarith
  have hC := hf x hxlo hxur
  have hb0 : 0 ≤ x+W x := by
    by_contra! hn'
    have hempty : primesBetween x (x+W x) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have h := (Finset.mem_filter.mp hp).2
      have hp0 : (0:ℝ) ≤ p := by positivity
      linarith [h.2]
    rw [hempty,Finset.card_empty,Nat.cast_zero] at hC
    exact (not_lt_of_ge (mul_nonneg hq (sqrt_nonneg _))) hC
  have hsub := card_mono_window (a:=x) le_rfl hR hb0
  have hsubr : ((primesBetween x (x+W x)).card:ℝ) ≤ (primesBetween x r).card := by
    exact_mod_cast hsub
  exact ⟨(add_le_add (le_refl l) hwl).trans_lt hfit.1,hfit.2,hf l le_rfl hlr,
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hxlo) hq).trans_lt (hC.trans_le hsubr)⟩

theorem fap_forward_real (H : AnalyticInputs) (h : OldFapScalars)
    {x : ℝ} (hx : exp 42 ≤ x) :
    (0:ℝ)*sqrt x < ((primesBetween x (x+reach widthF x)).card:ℝ) := by
  have hx0 := (exp_pos 42).trans_le hx
  obtain ⟨p,hp,hl,hr⟩ := fap_contour H h (log x) (log_at_least hx)
  rw [exp_log hx0] at hl hr
  have hb : 0 ≤ x+reach widthF x := by
    have hp' : (0:ℝ) ≤ p := by positivity
    exact (hp'.trans_lt hr).le
  have hc := Finset.card_pos.mpr ⟨p,(mem_primesBetween hb p).mpr ⟨hp,hl,hr⟩⟩
  simpa using (show (0:ℝ) < ((primesBetween x (x+reach widthF x)).card:ℝ) by exact_mod_cast hc)

theorem pop_forward_real (H : AnalyticInputs) {x : ℝ} (hx : exp 42 ≤ x) :
    (1/20:ℝ)*sqrt x < ((primesBetween x (x+reach widthP x)).card:ℝ) := by
  have h := population_contour H (log x) (log_at_least hx)
  rw [exp_log ((exp_pos 42).trans_le hx)] at h
  exact h

theorem analytic_narrow_cubes (H : AnalyticInputs) (h : OldFapScalars)
    (n : ℕ) (hn : 1202605 ≤ n) :
    HasCollars n (reach widthF (cube n)) (reach widthF (cube (n+1))) 0 := by
  have ha := (exp42_iff n).mpr hn
  have hb := (exp42_iff (n+1)).mpr (by omega)
  have h0 : ∀ t : ℝ, 42 ≤ t → 0 ≤ widthF t := fun _ ht =>
    (by norm_num : (0:ℝ) ≤ 2/3).trans (widthF_bounds ht).1
  have hb0 : 0 ≤ reach widthF (cube (n+1)) := by
    unfold reach
    exact mul_nonneg (mul_nonneg (h0 _ (log_at_least hb)) (sqrt_nonneg _))
      (log_nonneg (one_le_of_exp (by norm_num) hb))
  exact collars_of_forward (by omega : 2981 ≤ n) ha (reach_mono (by norm_num) widthF_mono h0)
    hb0 (reach_le (by norm_num) hb ((widthF_bounds (log_at_least hb)).2.trans (by norm_num)))
    0 le_rfl (fun _ hx _ => fap_forward_real H h (ha.trans hx))

theorem analytic_rank_cubes (H : AnalyticInputs) (n : ℕ) (hn : 1202605 ≤ n) :
    HasCollars n (reach widthP (cube n)) (reach widthP (cube (n+1))) (1/20) := by
  have ha := (exp42_iff n).mpr hn
  have hb := (exp42_iff (n+1)).mpr (by omega)
  have h0 : ∀ t : ℝ, 42 ≤ t → 0 ≤ widthP t := fun _ ht =>
    (by norm_num : (0:ℝ) ≤ 4/5).trans (widthP_bounds ht).1
  have hb0 : 0 ≤ reach widthP (cube (n+1)) := by
    unfold reach
    exact mul_nonneg (mul_nonneg (h0 _ (log_at_least hb)) (sqrt_nonneg _))
      (log_nonneg (one_le_of_exp (by norm_num) hb))
  exact collars_of_forward (by omega : 2981 ≤ n) ha (reach_mono (by norm_num) widthP_mono h0)
    hb0 (reach_le (by norm_num) hb ((widthP_bounds (log_at_least hb)).2.trans (by norm_num)))
    (1/20) (by norm_num) (fun _ hx _ => pop_forward_real H (ha.trans hx))

theorem finite_geometry {n : ℕ} (hn : 12 ≤ n) {d : ℝ} (hd : 0 ≤ d)
    (hD : d ≤ (5/4:ℝ)*sqrt ((n+1:ℕ):ℝ)) :
    cube n + d*sqrt (cube n) < middle n ∧
      middle n < cube (n+1)-d*sqrt (cube (n+1)) ∧
      cube n+d*sqrt (cube n) ≤ cube (n+1) ∧ 1 ≤ cube (n+1)-d*sqrt (cube (n+1)) := by
  have h := finite_in_half hn hd hD
  have hnr : cube n ≤ cube (n+1) := cube_mono (by omega)
  have hl : cube n + d*sqrt (cube n) < middle n :=
    (add_le_add (le_refl (cube n)) (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hnr) hd)).trans_lt h.1
  have h₁ : (1:ℝ) ≤ cube n := (by norm_num [cube] : (1:ℝ) ≤ cube 12).trans (cube_mono hn)
  have hm₁ : (1:ℝ) ≤ middle n := by unfold middle; linarith
  have hmr : middle n ≤ cube (n+1) := by unfold middle; linarith
  exact ⟨hl,h.2,hl.le.trans hmr,hm₁.trans h.2.le⟩

theorem finite_narrow_cubes (B : ButheTheta1617) (n : ℕ) (hn : 12 ≤ n)
    (htop : n ≤ 2154433) :
    HasCollars n ((5/2)*sqrt (cube n)) ((5/2)*sqrt (cube (n+1))) 0 := by
  have hs : (2:ℝ) ≤ sqrt ((n+1:ℕ):ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr
    (by norm_num; exact_mod_cast (show 4 ≤ n+1 by omega))
  obtain ⟨hl,hr,hlt,hrt⟩ := finite_geometry hn (by norm_num : (0:ℝ) ≤ 5/2) (by linarith)
  have ht := (buthe_top_iff n).mpr htop
  have hl₄ : (41:ℝ)^2 ≤ cube n := (by norm_num [cube] : (41:ℝ)^2 ≤ cube 12).trans (cube_mono hn)
  have hnr : cube n ≤ cube (n+1) := cube_mono (by omega)
  have he := buthe_short_right B hl₄ (hlt.trans ht)
  have he' := buthe_short_left B (hl₄.trans hnr) hrt ht
  refine ⟨hl,hr,?_,?_⟩ <;> rw [zero_mul]
  · exact_mod_cast he
  · exact_mod_cast he'

theorem finite_rank_cubes (B : ButheTheta1617) (n : ℕ) (hn : 16 ≤ n)
    (htop : n ≤ 2154433) :
    HasCollars n (5*sqrt (cube n)) (5*sqrt (cube (n+1))) (1/20) := by
  have hs : (4:ℝ) ≤ sqrt ((n+1:ℕ):ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr
    (by norm_num; exact_mod_cast (show 16 ≤ n+1 by omega))
  obtain ⟨hl,hr,hlt,hrt⟩ := finite_geometry (by omega : 12 ≤ n)
    (by norm_num : (0:ℝ) ≤ 5) (by linarith)
  have ht := (buthe_top_iff n).mpr htop
  have hl₄ : (64:ℝ)^2 ≤ cube n := (by norm_num [cube] : (64:ℝ)^2 ≤ cube 16).trans (cube_mono hn)
  have hnr : cube n ≤ cube (n+1) := cube_mono (by omega)
  have he := buthe_rank_right B hl₄ (hlt.trans ht)
  have he' := buthe_rank_left B (hl₄.trans hnr) hrt ht
  exact ⟨hl,hr,he,(mul_le_mul_of_nonneg_left (sqrt_le_sqrt hnr) (by norm_num)).trans_lt he'⟩

def shortAt (n : ℕ) (x : ℝ) : ℝ :=
  if n ≤ 2154433 then (5/2)*sqrt x else reach widthF x

def rankAt (n : ℕ) (x : ℝ) : ℝ :=
  if n ≤ 2154433 then 5*sqrt x else reach widthP x

theorem prime_cubic_collars (H : AnalyticInputs) (B : ButheTheta1617)
    (n : ℕ) (hn : 12 ≤ n) :
    HasCollars n (shortAt n (cube n)) (shortAt n (cube (n+1))) 0 := by
  by_cases h : n ≤ 2154433
  · simpa [shortAt,h] using finite_narrow_cubes B n hn h
  · simpa [shortAt,h] using analytic_narrow_cubes H fap_scalar_recheck n (by omega)

theorem rank_cubic_collars (H : AnalyticInputs) (B : ButheTheta1617)
    (n : ℕ) (hn : 16 ≤ n) :
    HasCollars n (rankAt n (cube n)) (rankAt n (cube (n+1))) (1/20) := by
  by_cases h : n ≤ 2154433
  · simpa [rankAt,h] using finite_rank_cubes B n hn h
  · simpa [rankAt,h] using analytic_rank_cubes H n (by omega)

theorem twoHalves_of_collars {n : ℕ} {L R q : ℝ} (hq : 0 ≤ q)
    (H : HasCollars n L R q) : TwoHalves n := by
  obtain ⟨hL,hR,hp,hq'⟩ := H
  have hR0 := cube_nonneg (n+1)
  have hL0 : 0 ≤ cube n + L := by
    by_contra! h
    have he : primesBetween (cube n) (cube n+L) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hh := (Finset.mem_filter.mp hp).2.2
      have h0 : (0:ℝ) ≤ p := by positivity
      linarith
    rw [he,Finset.card_empty,Nat.cast_zero] at hp
    exact (not_lt_of_ge (mul_nonneg hq (sqrt_nonneg _))) hp
  have hp' : 0 < (primesBetween (cube n) (cube n + L)).card := by
    exact_mod_cast (mul_nonneg hq (sqrt_nonneg _)).trans_lt hp
  have hq'' : 0 < (primesBetween (cube (n+1)-R) (cube (n+1))).card := by
    exact_mod_cast (mul_nonneg hq (sqrt_nonneg _)).trans_lt hq'
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hp'
  obtain ⟨q,hq⟩ := Finset.card_pos.mp hq''
  obtain ⟨hp,hpl,hpr⟩ := (mem_primesBetween hL0 p).mp hp
  obtain ⟨hq,hql,hqr⟩ := (mem_primesBetween hR0 q).mp hq
  exact ⟨p,q,hp,hq,hpl,hpr.trans hL,hR.trans hql,hqr⟩

theorem two_halves_exact_threshold (H : AnalyticInputs) (B : ButheTheta1617) (n : ℕ) :
    TwoHalves n ↔ 1 ≤ n := by
  constructor
  · intro h
    by_contra! hn
    have he : n = 0 := by omega
    exact zero_not_twoHalves (he ▸ h)
  · intro hn
    by_cases hh : n ≤ 11
    · exact twoHalves_small n hn hh
    · exact twoHalves_of_collars le_rfl (prime_cubic_collars H B n (by omega))

theorem rank_union (H : AnalyticInputs) (B : ButheTheta1617) (n : ℕ) (hn : 16 ≤ n) :
    let L := rankAt n (cube n)
    let R := rankAt n (cube (n+1))
    let U := primesBetween (cube n) (cube n+L) ∪ primesBetween (cube (n+1)-R) (cube (n+1))
    U ⊆ primesBetween (cube n) (cube (n+1)) ∧ sqrt (cube n)/10 < (U.card:ℝ) := by
  classical
  dsimp only
  let L := rankAt n (cube n)
  let R := rankAt n (cube (n+1))
  let A := primesBetween (cube n) (cube n+L)
  let D := primesBetween (cube (n+1)-R) (cube (n+1))
  obtain ⟨hL,hR,hA,hD⟩ := rank_cubic_collars H B n hn
  change (1/20:ℝ)*sqrt (cube n) < (A.card:ℝ) at hA
  change (1/20:ℝ)*sqrt (cube n) < (D.card:ℝ) at hD
  have hD0 := cube_nonneg (n+1)
  have hA0 : 0 ≤ cube n+L := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < A.card by
      exact_mod_cast (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/20) (sqrt_nonneg _)).trans_lt hA)
    exact (show (0:ℝ) ≤ p by positivity).trans (Finset.mem_filter.mp hp).2.2.le
  have hAD : Disjoint A D := Finset.disjoint_left.mpr (by
    intro p hp hq
    have h₂ := ((mem_primesBetween hA0 p).mp hp).2.2
    have h₃ := ((mem_primesBetween hD0 p).mp hq).2.1
    exact (not_lt_of_gt h₂) (hL.trans (hR.trans h₃)))
  have hcount := Finset.card_union_of_disjoint hAD
  have hm : cube n < middle n ∧ middle n < cube (n+1) := by
    have h := cube_strictMono (show n < n+1 by omega)
    unfold middle
    constructor <;> linarith
  change A ∪ D ⊆ _ ∧ _ < ((A ∪ D).card:ℝ)
  constructor
  · intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · obtain ⟨hp,hl,hr⟩ := (mem_primesBetween hA0 p).mp hp
      exact (mem_primesBetween hD0 p).mpr ⟨hp,hl,hr.trans (hL.trans hm.2)⟩
    · obtain ⟨hp,hl,hr⟩ := (mem_primesBetween hD0 p).mp hp
      exact (mem_primesBetween hD0 p).mpr ⟨hp,hm.1.trans (hR.trans hl),hr⟩
  · rw [hcount,Nat.cast_add]
    linarith

#print axioms analytic_narrow_cubes
#print axioms analytic_rank_cubes
#print axioms prime_cubic_collars
#print axioms rank_cubic_collars
#print axioms two_halves_exact_threshold
#print axioms rank_union
end CubeCollars
