/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import FrontierPrimitivePack

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set IEANTN.PrimeWindows
namespace CubeCollars

def cube (n : ℕ) : ℝ := (n:ℝ)^3
def middle (n : ℕ) : ℝ := (cube n + cube (n+1))/2

theorem cube_nonneg (n : ℕ) : 0 ≤ cube n := by unfold cube; positivity
theorem cube_mono : Monotone cube := by
  intro a b h
  unfold cube
  gcongr
theorem cube_strictMono : StrictMono cube := by
  intro a b h
  unfold cube
  exact pow_lt_pow_left₀ (by exact_mod_cast h) (by positivity) (by decide)

theorem exp_integer (n : ℕ) : exp (n:ℝ) = (exp 1)^n := by
  rw [← exp_nat_mul, mul_one]

theorem exp8_enclosure : (2980:ℝ) < exp 8 ∧ exp 8 < (2981:ℝ) := by
  rw [show exp (8:ℝ) = (exp 1)^8 from exp_integer 8]
  exact ⟨(by norm_num : (2980:ℝ) < (2.7182818283:ℝ)^8).trans
      (pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (by decide)),
    (pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos _).le (by decide)).trans
      (by norm_num : (2.7182818286:ℝ)^8 < 2981)⟩

theorem exp14_enclosure : (1202604:ℝ) < exp 14 ∧ exp 14 < (1202605:ℝ) := by
  rw [show exp (14:ℝ) = (exp 1)^14 from exp_integer 14]
  exact ⟨(by norm_num : (1202604:ℝ) < (2.7182818283:ℝ)^14).trans
      (pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (by decide)),
    (pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos _).le (by decide)).trans
      (by norm_num : (2.7182818286:ℝ)^14 < 1202605)⟩

theorem exp42_iff (n : ℕ) : exp 42 ≤ cube n ↔ 1202605 ≤ n := by
  rw [show exp (42:ℝ) = (exp 14)^3 by rw [← exp_nat_mul]; norm_num]
  constructor
  · intro h
    by_contra hn
    have h' : (n:ℝ) ≤ 1202604 := by exact_mod_cast (show n ≤ 1202604 by omega)
    have hpow := pow_lt_pow_left₀ (h'.trans_lt exp14_enclosure.1)
      (show 0 ≤ (n:ℝ) by positivity) (show (3:ℕ) ≠ 0 by decide)
    exact (not_lt_of_ge h) hpow
  · intro hn
    have h' : (1202605:ℝ) ≤ n := by exact_mod_cast hn
    exact (pow_lt_pow_left₀ (exp14_enclosure.2.trans_le h') (exp_pos _).le
      (show (3:ℕ) ≠ 0 by decide)).le

theorem exp24_iff (n : ℕ) : exp 24 ≤ cube n ↔ 2981 ≤ n := by
  rw [show exp (24:ℝ) = (exp 8)^3 by rw [← exp_nat_mul]; norm_num]
  constructor
  · intro h
    by_contra hn
    have h' : (n:ℝ) ≤ 2980 := by exact_mod_cast (show n ≤ 2980 by omega)
    have hpow := pow_lt_pow_left₀ (h'.trans_lt exp8_enclosure.1)
      (show 0 ≤ (n:ℝ) by positivity) (show (3:ℕ) ≠ 0 by decide)
    exact (not_lt_of_ge h) hpow
  · intro hn
    have h' : (2981:ℝ) ≤ n := by exact_mod_cast hn
    exact (pow_lt_pow_left₀ (exp8_enclosure.2.trans_le h') (exp_pos _).le
      (show (3:ℕ) ≠ 0 by decide)).le

theorem buthe_top_iff (n : ℕ) : cube (n+1) ≤ (10:ℝ)^19 ↔ n ≤ 2154433 := by
  constructor
  · intro h
    by_contra hn
    have h' : cube 2154435 ≤ cube (n+1) := cube_mono (by omega)
    have hh : (10:ℝ)^19 < cube 2154435 := by norm_num [cube]
    exact (not_lt_of_ge h) (hh.trans_le h')
  · intro h
    have h' : cube (n+1) ≤ cube 2154434 := cube_mono (by omega)
    exact h'.trans (by norm_num [cube])

theorem buthe_bottom_iff (n : ℕ) : (1423:ℝ) ≤ cube n ↔ 12 ≤ n := by
  constructor
  · intro h
    by_contra hn
    exact (not_lt_of_ge h) ((cube_mono (show n ≤ 11 by omega)).trans_lt (by norm_num [cube]))
  · intro h
    exact (by norm_num [cube] : (1423:ℝ) ≤ cube 12).trans (cube_mono h)

theorem sqrt_cube (z : ℝ) (hz : 0 ≤ z) : sqrt (z^3) = z*sqrt z := by
  rw [show z^3 = z^2*z by ring, sqrt_mul (sq_nonneg _), sqrt_sq hz]

theorem log_le_sqrt_div_six {y : ℝ} (hy : (54:ℝ)^2 ≤ y) :
    log y ≤ sqrt y/6 := by
  have h0 : 0 ≤ y := (by norm_num : (0:ℝ) ≤ 54^2).trans hy
  have hs : (54:ℝ) ≤ sqrt y := (le_sqrt (by norm_num) h0).mpr hy
  have hL : log (54:ℝ) ≤ 4 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    rw [show exp (4:ℝ) = (exp 1)^4 from exp_integer 4]
    exact (by norm_num : (54:ℝ) ≤ (2.7182818283:ℝ)^4).trans
      (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _)
  have hh := log_le_sub_one_of_pos (show 0 < sqrt y/54 by positivity)
  rw [log_div (by linarith : sqrt y ≠ 0) (by norm_num), log_sqrt h0] at hh
  linarith

theorem sqrt_log_cube_le {n : ℕ} (hn : 2916 ≤ n) :
    sqrt (cube n)*log (cube n) ≤ (n:ℝ)^2/2 := by
  have hn0 : (0:ℝ) ≤ n := by positivity
  have hh : (54:ℝ)^2 ≤ n := by
    norm_num
    exact_mod_cast hn
  have hlog := log_le_sqrt_div_six hh
  unfold cube
  rw [sqrt_cube _ hn0, log_pow, Nat.cast_ofNat]
  calc
    _ ≤ (n:ℝ)*sqrt n*(sqrt n/2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlog]) (mul_nonneg hn0 (sqrt_nonneg n))
    _ = _ := by linear_combination ((n:ℝ)/2) * sq_sqrt hn0

theorem width_in_half {n : ℕ} (hn : 12 ≤ n) {w : ℝ}
    (hw : w ≤ (5/4:ℝ)*((n:ℝ)+1)^2) :
    cube n + w < middle n ∧ middle n < cube (n+1)-w := by
  have hn' : (12:ℝ) ≤ n := by exact_mod_cast hn
  unfold middle cube
  push_cast
  constructor <;> nlinarith [mul_nonneg (show (0:ℝ) ≤ n by positivity)
    (show (0:ℝ) ≤ (n:ℝ)-12 by linarith)]

theorem analytic_in_half {n : ℕ} (hn : 2981 ≤ n) {w : ℝ}
    (hw : w ≤ (103/100:ℝ)*sqrt (cube (n+1))*log (cube (n+1))) :
    cube n + w < middle n ∧ middle n < cube (n+1)-w := by
  apply width_in_half (by omega : 12 ≤ n)
  have hx := sqrt_log_cube_le (by omega : 2916 ≤ n+1)
  have hY := mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 103/100)
  rw [mul_assoc] at hw
  push_cast at hY
  nlinarith only [hw,hY, sq_nonneg ((n:ℝ)+1)]

theorem finite_in_half {n : ℕ} (hn : 12 ≤ n) {d : ℝ} (hd : 0 ≤ d)
    (hroot : d ≤ (5/4:ℝ)*sqrt ((n+1:ℕ):ℝ)) :
    cube n + d*sqrt (cube (n+1)) < middle n ∧
      middle n < cube (n+1)-d*sqrt (cube (n+1)) := by
  apply width_in_half hn
  have hz : (0:ℝ) ≤ ((n+1:ℕ):ℝ) := by positivity
  unfold cube
  rw [sqrt_cube _ hz]
  calc
    _ ≤ (5/4:ℝ)*sqrt ((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)*sqrt ((n+1:ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_right hroot (mul_nonneg hz (sqrt_nonneg ((n+1:ℕ):ℝ)))
    _ = _ := by
      push_cast
      linear_combination (5/4:ℝ)*((n:ℝ)+1) * sq_sqrt (by positivity : (0:ℝ) ≤ (n:ℝ)+1)

def TwoHalves (n : ℕ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
    cube n < (p:ℝ) ∧ (p:ℝ) < middle n ∧ middle n < (q:ℝ) ∧ (q:ℝ) < cube (n+1)

theorem twoHalves_small (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 11) : TwoHalves n := by
  unfold TwoHalves
  interval_cases n
  · exact ⟨2,7,by decide +kernel,by decide +kernel,by norm_num [cube,middle],by norm_num [cube,middle],by norm_num [cube,middle],by norm_num [cube,middle]⟩
  · exact ⟨11,23,by decide +kernel,by decide +kernel,by norm_num [cube,middle],by norm_num [cube,middle],by norm_num [cube,middle],by norm_num [cube,middle]⟩
  · exact ⟨29,61,by decide +kernel,by decide +kernel,by norm_num [cube,middle],by norm_num [cube,middle],by norm_num [cube,middle],by norm_num [cube,middle]⟩
  · exact ⟨67,113,by decide +kernel,by decide +kernel,by norm_num [cube,middle],by norm_num [cube,middle],by norm_num [cube,middle],by norm_num [cube,middle]⟩
  · exact ⟨127,211,by decide +kernel,by decide +kernel,by norm_num [cube,middle],by norm_num [cube,middle],by norm_num [cube,middle],by norm_num [cube,middle]⟩
  · exact ⟨223,337,by decide +kernel,by decide +kernel,by norm_num [cube,middle],by norm_num [cube,middle],by norm_num [cube,middle],by norm_num [cube,middle]⟩
  · exact ⟨347,509,by decide +kernel,by decide +kernel,by norm_num [cube,middle],by norm_num [cube,middle],by norm_num [cube,middle],by norm_num [cube,middle]⟩
  · exact ⟨521,727,by decide +kernel,by decide +kernel,by norm_num [cube,middle],by norm_num [cube,middle],by norm_num [cube,middle],by norm_num [cube,middle]⟩
  · exact ⟨733,997,by decide +kernel,by decide +kernel,by norm_num [cube,middle],by norm_num [cube,middle],by norm_num [cube,middle],by norm_num [cube,middle]⟩
  · exact ⟨1009,1327,by decide +kernel,by decide +kernel,by norm_num [cube,middle],by norm_num [cube,middle],by norm_num [cube,middle],by norm_num [cube,middle]⟩
  · exact ⟨1361,1723,by decide +kernel,by decide +kernel,by norm_num [cube,middle],by norm_num [cube,middle],by norm_num [cube,middle],by norm_num [cube,middle]⟩

theorem zero_not_twoHalves : ¬ TwoHalves 0 := by
  rintro ⟨p,_,hp,_,_,hl,_,_⟩
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  norm_num [middle,cube] at hl
  linarith

#print axioms exp42_iff
#print axioms buthe_top_iff
#print axioms twoHalves_small
end CubeCollars
