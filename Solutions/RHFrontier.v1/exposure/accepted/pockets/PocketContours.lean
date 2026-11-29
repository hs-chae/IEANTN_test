/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import PocketProviders

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set MeasureTheory
open RH080Next.Explicit IEANTN.PrimeWindows
open RHFrontier.Exposure.Primitives
namespace CubeCollars

def reserve (a U B t : ℝ) : ℝ := (U * log (t/a) + B) / t
def widthF (t : ℝ) : ℝ := (UF - 2 * reserve 3 UF (86/100) t) / DF
def widthP (t : ℝ) : ℝ := (UP + 1/10 - 2 * reserve (5/2) UP (97/100) t) / DP

theorem log_div_ge_one {a t : ℝ} (ha : 0 < a) (h : 3*a ≤ t) :
    1 ≤ log (t/a) := by
  have h3 : 3 ≤ t/a := (le_div_iff₀ ha).mpr (by linarith)
  exact (le_log_iff_exp_le (by linarith : 0 < t/a)).mpr (exp_one_lt_three.le.trans h3)

theorem reserve_anti {a U B x y : ℝ}
    (ha : 0 < a) (hU : 0 ≤ U) (hB : 0 ≤ B) (hx : 0 < x) (ha3 : 3*a ≤ x)
    (hxy : x ≤ y) : reserve a U B y ≤ reserve a U B x := by
  have hy : 0 < y := hx.trans_le hxy
  have hl := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at hl
  have hlt : log (y / a) - log (x / a) ≤ (y-x)/x := by
    rw [log_div hy.ne' ha.ne', log_div hx.ne' ha.ne']
    rw [sub_div, div_self hx.ne']
    linarith
  have hlm := (le_div_iff₀ hx).mp hlt
  have hnum : U ≤ U * log (x/a) + B := by
    linarith [mul_le_mul_of_nonneg_left (log_div_ge_one ha ha3) hU]
  unfold reserve
  apply (div_le_div_iff₀ hy hx).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hlm hU,
    mul_le_mul_of_nonneg_right hnum (sub_nonneg.mpr hxy)]

theorem widthF_mono : MonotoneOn widthF (Ici 42) := by
  intro x hx y _ hxy
  change 42 ≤ x at hx
  unfold widthF
  apply div_le_div_of_nonneg_right _ (by norm_num)
  linarith only [reserve_anti (a:=3) (U:=UF) (B:=86/100) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) (by linarith) hxy]

theorem widthP_mono : MonotoneOn widthP (Ici 42) := by
  intro x hx y _ hxy
  change 42 ≤ x at hx
  unfold widthP
  apply div_le_div_of_nonneg_right _ (by norm_num)
  linarith only [reserve_anti (a:=5/2) (U:=UP) (B:=97/100) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) (by linarith) hxy]

theorem widthF_bounds {t : ℝ} (ht : 42 ≤ t) :
    (2/3:ℝ) ≤ widthF t ∧ widthF t ≤ (852/1000:ℝ) := by
  constructor
  · apply le_trans _ (widthF_mono (show (42:ℝ) ∈ Ici 42 from mem_Ici.mpr le_rfl) ht ht)
    have hl : log (42/3:ℝ) ≤ (13863/5000:ℝ) :=
      (log_le_log (by norm_num) (by norm_num : (42/3:ℝ) ≤ 16)).trans log_sixteen_upper
    unfold widthF reserve
    norm_num [DF,UF] at hl ⊢
    linarith
  · have hlog := log_div_ge_one (a:=3) (t:=t) (by norm_num) (by linarith)
    have hr : 0 ≤ reserve 3 UF (86/100) t := by
      unfold reserve
      exact div_nonneg (by linarith only [mul_le_mul_of_nonneg_left hlog (by norm_num : 0 ≤ UF)])
        (by linarith)
    unfold widthF
    apply (div_le_iff₀ (by norm_num : 0 < DF)).mpr
    norm_num [DF,UF] at hr ⊢
    linarith

theorem widthP_bounds {t : ℝ} (ht : 42 ≤ t) :
    (4/5:ℝ) ≤ widthP t ∧ widthP t ≤ 1 := by
  constructor
  · apply le_trans _ (widthP_mono (show (42:ℝ) ∈ Ici 42 from mem_Ici.mpr le_rfl) ht ht)
    have hl : log (42/(5/2):ℝ) ≤ (33/10:ℝ) := by
      calc
        _ ≤ log ((3:ℝ)^3) := log_le_log (by norm_num) (by norm_num)
        _ = 3*log 3 := by rw [Real.log_pow]; norm_num
        _ ≤ _ := by linarith [Real.log_three_lt_d9]
    unfold widthP reserve
    norm_num [DP,UP] at hl ⊢
    linarith
  · have hlog := log_div_ge_one (a:=5/2) (t:=t) (by norm_num) (by linarith)
    have hr : 0 ≤ reserve (5/2) UP (97/100) t := by
      unfold reserve
      exact div_nonneg (by linarith only [mul_le_mul_of_nonneg_left hlog (by norm_num : 0 ≤ UP)])
        (by linarith)
    unfold widthP
    apply (div_le_iff₀ (by norm_num : 0 < DP)).mpr
    norm_num [DP,UP] at hr ⊢
    linarith

theorem residual_widthF {t : ℝ} (ht : 42 ≤ t) :
    (2/1000:ℝ) ≤ explicitResidual (widthF t) DF UF KF t := by
  have ht0 : 0 < t := by linarith
  have h := (widthF_bounds ht).1
  have hl : log (t/3) ≤ log (widthF t*t/2) := by
    apply log_le_log (by positivity)
    linarith [mul_le_mul_of_nonneg_right h ht0.le]
  have h1 : (widthF t*DF-UF)*t/2 = -(UF*log (t/3)+86/100) := by
    unfold widthF reserve
    field_simp [ht0.ne', show DF ≠ 0 by norm_num]
    <;> ring
  unfold explicitResidual
  rw [h1]
  linarith only [mul_le_mul_of_nonneg_left hl (by norm_num : 0 ≤ UF)]

theorem residual_widthP {t : ℝ} (ht : 42 ≤ t) :
    t/20 + (1/100:ℝ) ≤ explicitResidual (widthP t) DP UP KP t := by
  have ht0 : 0 < t := by linarith
  have h := (widthP_bounds ht).1
  have hl : log (t/(5/2)) ≤ log (widthP t*t/2) := by
    apply log_le_log (by positivity)
    linarith [mul_le_mul_of_nonneg_right h ht0.le]
  have h1 : (widthP t*DP-UP)*t/2 = t/20-(UP*log (t/(5/2))+97/100) := by
    unfold widthP reserve
    field_simp [ht0.ne', show DP ≠ 0 by norm_num]
    <;> ring
  unfold explicitResidual
  rw [h1]
  linarith only [mul_le_mul_of_nonneg_left hl (by norm_num : 0 ≤ UP)]

theorem mem_primesBetween {a b : ℝ} (hb : 0 ≤ b) (p : ℕ) :
    p ∈ primesBetween a b ↔ Nat.Prime p ∧ a < (p:ℝ) ∧ (p:ℝ) < b := by
  classical
  unfold primesBetween
  rw [Finset.mem_filter, Nat.mem_primesLE, Nat.le_floor_iff hb]
  constructor
  · rintro ⟨⟨_,hp⟩,ha,hb'⟩
    exact ⟨hp,ha,hb'⟩
  · rintro ⟨hp,ha,hb'⟩
    exact ⟨⟨hb'.le,hp⟩,ha,hb'⟩

theorem realPrimesIoc_card_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (realPrimesIoc a b).card ≤ (primesBetween a b).card + 1 := by
  classical
  let C := realPrimesIoc a b
  have hC : C.filter (fun p : ℕ => (p:ℝ) < b) = primesBetween a b := by
    ext p
    rw [Finset.mem_filter, mem_primesBetween hb, mem_realPrimesIoc a b ha hb p]
    constructor
    · rintro ⟨⟨hp,hpa,_⟩,hpb⟩
      exact ⟨hp,hpa,hpb⟩
    · rintro ⟨hp,hpa,hpb⟩
      exact ⟨⟨hp,hpa,hpb.le⟩,hpb⟩
  have hV : (C.filter (fun p : ℕ => ¬(p:ℝ) < b)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    rw [Finset.mem_filter, mem_realPrimesIoc a b ha hb] at hp hq
    have he : (p:ℝ) = q := by
      have hp' : b ≤ (p:ℝ) := le_of_not_gt hp.2
      have hq' : b ≤ (q:ℝ) := le_of_not_gt hq.2
      exact (le_antisymm hp.1.2.2 hp').trans (le_antisymm hq.1.2.2 hq').symm
    exact_mod_cast he
  have hh := Finset.card_filter_add_card_filter_not (s:=C) (p:=fun p : ℕ => (p:ℝ) < b)
  rw [hC] at hh
  change C.card ≤ _
  omega

theorem card_mono_window {a b u v : ℝ} (ha : a ≤ u) (hb : v ≤ b)
    (hv : 0 ≤ v) :
    (primesBetween u v).card ≤ (primesBetween a b).card := by
  have hB := hv.trans hb
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hp,hl,hr⟩ := (mem_primesBetween hv p).mp hp
  exact (mem_primesBetween hB p).mpr ⟨hp,ha.trans_lt hl,hr.trans_le hb⟩

theorem fap_contour (H : AnalyticInputs) (h : OldFapScalars) (t : ℝ) (ht : 42 ≤ t) :
    ∃ p : ℕ, Nat.Prime p ∧ exp t < (p:ℝ) ∧
      (p:ℝ) < exp t + widthF t * sqrt (exp t) * log (exp t) := by
  have hc : (1/2:ℝ) ≤ widthF t := (by norm_num : (1/2:ℝ) ≤ 2/3).trans (widthF_bounds ht).1
  have hc1 := (widthF_bounds ht).2
  have hd := (halfLogWidth_bounds (widthF t) t hc (hc1.trans (by norm_num)) ht).1
  have hr := (residual_widthF ht).trans_lt (fap_residual H h (widthF t) t hc hc1 ht)
  obtain ⟨p,hp,hlo,hhi⟩ := strict_prime_of_central_lower fapNodes 80 (halfLogWidth (widthF t) t) t 1 _
    ht hd.le (by norm_num) (by norm_num) h.2.2.2.2.2.2.2
    (by norm_num : (1/1000000:ℝ) ≤ 2/1000) hr.le
  rw [central_right_endpoint (widthF t) t hc ht] at hhi
  exact ⟨p,hp,hlo,hhi⟩

theorem population_contour (H : AnalyticInputs) (t : ℝ) (ht : 42 ≤ t) :
    (1/20:ℝ)*sqrt (exp t) <
      ((primesBetween (exp t) (exp t+widthP t*sqrt (exp t)*log (exp t))).card : ℝ) := by
  let c := widthP t
  let d := halfLogWidth c t
  let a := exp t
  let b := exp (t+2*d)
  have hc : (1/2:ℝ) ≤ c := (by norm_num : (1/2:ℝ) ≤ 4/5).trans (widthP_bounds ht).1
  have hc1 : c ≤ 1 := (widthP_bounds ht).2
  have hd := (halfLogWidth_bounds c t hc hc1 ht).1
  have hR := (residual_widthP ht).trans_lt (pop_residual H c t hc hc1 ht)
  have hM := centralPrimeSum_le_count pop 80 d t 1 (by linarith) hd.le (by norm_num)
    (fun v => (RHFrontier.Population.window_amplitude_bound v).trans (by norm_num))
  have hcard := realPrimesIoc_card_le (a:=a) (b:=b) (exp_pos _).le (exp_pos _).le
  have hcardr : ((realPrimesIoc a b).card:ℝ) ≤ (primesBetween a b).card + 1 := by
    exact_mod_cast hcard
  have ht0 : 0 < t := by linarith
  have hwpos : 0 < t*exp (-t/2) := mul_pos ht0 (exp_pos _)
  have hbound : t*exp (-t/2) < (1/100:ℝ) := by
    have hm := polynomial_exp_decay t ht 1 (by norm_num) (by norm_num)
    norm_num at hm
    exact hm.trans_lt ((mul_lt_mul_of_pos_left exp_neg_twenty_one_upper
      (by norm_num : (0:ℝ)<42)).trans (by norm_num))
  have hR' : t/20 + (1/100:ℝ) < t*exp (-t/2)*((primesBetween a b).card + 1) := by
    exact hR.trans_le ((by simpa only [one_mul] using hM :
      centralPrimeSum pop 80 d t ≤ t*exp (-t/2)*(realPrimesIoc a b).card).trans
        (mul_le_mul_of_nonneg_left hcardr hwpos.le))
  have hh : t/20 < t*exp (-t/2)*(primesBetween a b).card := by
    rw [mul_add,mul_one] at hR'
    linarith
  have hId : t*exp (-t/2)*((1/20:ℝ)*sqrt (exp t)) = t/20 := by
    rw [← exp_half, show -t/2 = -(t/2) by ring, exp_neg]
    field_simp
  rw [← hId] at hh
  have hFin := lt_of_mul_lt_mul_left hh hwpos.le
  rw [show b = exp t+c*sqrt (exp t)*log (exp t) from central_right_endpoint c t hc ht] at hFin
  exact hFin

#print axioms fap_contour
#print axioms population_contour
end CubeCollars
