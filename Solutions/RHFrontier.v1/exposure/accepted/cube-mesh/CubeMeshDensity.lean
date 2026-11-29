/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import CubeMeshPacking

namespace CubeWindow
open scoped Nat

theorem exp4_lower : (5459/100 : ℝ) < Real.exp 4 := by
  rw [show (4:ℝ) = (↑(4:ℕ):ℝ)*1 by norm_num, Real.exp_nat_mul]
  exact lt_trans (by norm_num) (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide))

theorem exp8_bounds : (2980 : ℝ) < Real.exp 8 ∧ Real.exp 8 < 2981 := by
  rw [show (8:ℝ) = (↑(8:ℕ):ℝ)*1 by norm_num, Real.exp_nat_mul]
  exact ⟨lt_trans (by norm_num) (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide)),
    lt_trans (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by decide)) (by norm_num)⟩

theorem sqrt_exp_log {y t k B : ℝ} (hy : 0 < y) (ht : t = Real.log y) (hk : k ≤ t)
    (_hB : 0 ≤ B) (hE : B ≤ Real.exp (k/2)) :
    B * (1 + (t-k)/2) ≤ Real.sqrt y := by
  have hs : Real.sqrt y = Real.exp (t/2) := by
    have hp := Real.exp_pos (t/2)
    have he : Real.exp (t/2)^2 = y := by
      rw [pow_two, ← Real.exp_add, show t/2+t/2 = t by ring, ht, Real.exp_log hy]
    nlinarith [Real.sq_sqrt hy.le, Real.sqrt_nonneg y,
      mul_pos hp (add_pos_of_pos_of_nonneg hp (Real.sqrt_nonneg y))]
  rw [hs, show t/2 = k/2+(t-k)/2 by ring, Real.exp_add]
  exact mul_le_mul hE (by linarith [Real.add_one_le_exp ((t-k)/2)]) (by linarith)
    (Real.exp_pos _).le

private theorem sqrt_cube {y : ℝ} (hy : 0 ≤ y) :
    Real.sqrt (y^3) = y * Real.sqrt y := by
  rw [show y^3 = y^2*y by ring, Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy]

structure CubeGeometry (y : ℝ) : Prop where
  y0 : 0 < y
  log8 : 8 ≤ Real.log y
  exp24 : Real.exp 24 ≤ y^3
  ab : y^3 < (y+1)^3
  a1 : 1 < y^3
  sqrt_ratio : Real.sqrt ((y+1)^3) ≤ (1001/1000 : ℝ) * Real.sqrt (y^3)
  log_upper : Real.log ((y+1)^3) ≤ 3*Real.log y + 1/500
  height_ratio : height ((y+1)^3) ≤ (1002/1000 : ℝ) * height (y^3)
  width_lower : Real.sqrt y ≤ (((y+1)^3-y^3)/height (y^3))*Real.log y

theorem cube_geometry {y : ℝ} (hy : Real.exp 8 ≤ y) : CubeGeometry y := by
  let a := y^3
  let b := (y+1)^3
  let t := Real.log y
  let r := (b-a)/height a
  have hy' := exp8_bounds.1.trans_le hy
  have hy0 : 0 < y := by linarith
  have ht8 : 8 ≤ t := by
    dsimp [t]
    rw [← Real.log_exp 8]
    exact Real.log_le_log (Real.exp_pos _) hy
  have ha : Real.exp 24 ≤ a := by
    dsimp [a]
    rw [show (24:ℝ) = (↑(3:ℕ):ℝ)*8 by norm_num, Real.exp_nat_mul]
    gcongr
  have hab : a < b := by dsimp [a,b]; gcongr <;> linarith
  have ha1 : 1 < a := by dsimp [a]; exact one_lt_pow₀ (by linarith) (by decide)
  have hb1 := ha1.trans hab
  have hha := height_pos ha1
  have hhb := height_pos hb1
  have hla : Real.log a = 3*t := by simp [a,t,Real.log_pow]
  have hlb := Real.log_pos hb1
  have hbs : Real.sqrt b ≤ (1001/1000 : ℝ) * Real.sqrt a := by
    have hh : y+1 ≤ (2981/2980 : ℝ)*y := by linarith
    have hpow : (y+1)^3 ≤ ((2981/2980 : ℝ)*y)^3 := by gcongr
    have hh' : (y+1)^3 ≤ (1001/1000 : ℝ)^2*y^3 := by
      calc
        _ ≤ ((2981/2980 : ℝ)*y)^3 := hpow
        _ = (2981/2980 : ℝ)^3*y^3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by dsimp [b]; positivity), Real.sq_sqrt (by dsimp [a]; positivity)]
    exact hh'
  have hbl : Real.log b ≤ 3*t + 1/500 := by
    have h : 0 < 1 + 1/y := by positivity
    have h1 := Real.log_le_sub_one_of_pos h
    have h2 : 1/y ≤ (1/2000 : ℝ) := by
      rw [div_le_iff₀ hy0]
      linarith
    have h3 : Real.log (y+1) = t + Real.log (1+1/y) := by
      dsimp [t]
      rw [← Real.log_mul hy0.ne' h.ne']
      congr 1
      field_simp
    dsimp [b]
    rw [Real.log_pow, h3]
    norm_num at *
    linarith
  have hbr : height b ≤ (1002/1000 : ℝ) * height a := by
    have hh : Real.log b ≤ (10009/10000 : ℝ) * Real.log a := by rw [hla]; linarith
    calc
      _ ≤ ((1001/1000)*Real.sqrt a)*((10009/10000)*Real.log a) :=
        mul_le_mul hbs hh hlb.le (by positivity)
      _ = ((1001/1000)*(10009/10000)) * height a := by unfold height; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hha.le
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 (by linarith)
  have hrt : Real.sqrt y ≤ r*t := by
    have hRa : r * height a = b-a := div_mul_cancel₀ _ hha.ne'
    have haux : (3 * Real.sqrt y) * Real.sqrt a ≤ b-a := by
      rw [show a=y^3 by rfl, sqrt_cube hy0.le]
      dsimp [b]
      have hid : (3 * Real.sqrt y) * (y * Real.sqrt y) = 3*y^2 := by
        rw [show (3 * Real.sqrt y) * (y * Real.sqrt y) =
          3*y*(Real.sqrt y)^2 by ring, Real.sq_sqrt hy0.le]; ring
      rw [hid]
      nlinarith
    rw [height,hla] at hRa
    apply (le_of_mul_le_mul_right ?_ hsa)
    calc
      _ = (3 * Real.sqrt y) * Real.sqrt a / 3 := by ring
      _ ≤ (b-a)/3 := by linarith
      _ = r*t*Real.sqrt a := by rw [← hRa]; ring
  exact ⟨hy0,ht8,ha,hab,ha1,hbs,hbl,hbr,hrt⟩

theorem cubic_mesh_density (ho : PrimeInterval.v4.optimized_strict_family)
    {y : ℝ} (hy : Real.exp 8 ≤ y) :
    (781/1000 : ℝ) * (((y+1)^3-y^3)/Real.log ((y+1)^3)) <
      ((primes (y^3) ((y+1)^3)).card : ℝ) := by
  let a := y^3
  let b := (y+1)^3
  let t := Real.log y
  let r := (b-a)/height a
  let m := ⌈r/16⌉₊
  obtain ⟨hy0,ht8,ha,hab,ha1,hbs,hbl,hbr,hrt⟩ := cube_geometry hy
  change Real.exp 24 ≤ a at ha
  change a < b at hab
  change 1 < a at ha1
  change Real.sqrt b ≤ _ * Real.sqrt a at hbs
  change Real.log b ≤ 3*t+1/500 at hbl
  change height b ≤ _ * height a at hbr
  change Real.sqrt y ≤ r*t at hrt
  change 8 ≤ t at ht8
  have hb1 := ha1.trans hab
  have hha := height_pos ha1
  have hlb := Real.log_pos hb1
  have hY := sqrt_exp_log hy0 (show t = Real.log y by rfl) ht8
    (show (0:ℝ) ≤ 5459/100 by norm_num)
    (show (5459/100:ℝ) ≤ Real.exp (8/2) by norm_num; exact exp4_lower.le)
  have hr6 : 6 < r := by
    by_contra! hh
    have h1 := mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ t)
    linarith
  have hm : 0 < m := Nat.ceil_pos.2 (by positivity : 0 < r/16)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hml : (m : ℝ) < r/16+1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ r/16)
  have hmu : r / 16 ≤ (m : ℝ) := Nat.le_ceil _
  have hmul : r * height a = b-a := div_mul_cancel₀ _ hha.ne'
  have hmin : (103/100 : ℝ)*height b ≤ (b-a)/m := by
    have hmr : 3*(m:ℝ) ≤ r := by linarith
    have h1 := mul_le_mul_of_nonneg_right hmr hha.le
    rw [hmul] at h1
    rw [le_div_iff₀ hmR]
    calc
      _ ≤ ((103/100 : ℝ)*((1002/1000)*height a))*m := by gcongr
      _ ≤ 3*m*height a := by
        have hp := mul_nonneg hmR.le hha.le
        nlinarith only [hp]
      _ ≤ _ := h1
  have hmax : (b-a)/m ≤ 16*height a := by
    rw [div_le_iff₀ hmR, ← hmul]
    have h := mul_le_mul_of_nonneg_right (show r ≤ 16*(m:ℝ) by linarith) hha.le
    nlinarith only [h]
  have hmesh := octic_mesh ho ha hab hm hmin hmax
  have hcost : 0 ≤ (18203/20000 : ℝ)*Real.log b - 21/5 := by
    have h := Real.log_le_log (Real.exp_pos 24) (ha.trans hab.le)
    rw [Real.log_exp] at h
    linarith
  have hLoss : (m:ℝ) * ((18203/20000 : ℝ)*Real.log b - 21/5) * Real.sqrt b ≤
      (8/9-781/1000 : ℝ)*(b-a) := by
    by_cases h1 : m = 1
    · rw [h1]
      push_cast
      rw [one_mul]
      have h2 : ((18203/20000 : ℝ)*Real.log b -21/5)*(1001/1000) ≤
          (8/9-781/1000 : ℝ)*3*Real.sqrt y := by linarith
      calc
        _ ≤ ((18203/20000 : ℝ)*Real.log b -21/5)*((1001/1000)*Real.sqrt a) :=
          mul_le_mul_of_nonneg_left hbs hcost
        _ = (((18203/20000 : ℝ)*Real.log b -21/5)*(1001/1000))*Real.sqrt a := by ring
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg a)
          have h3 : (0:ℝ) ≤ 3*y+1 := by linarith
          have hid : Real.sqrt y * Real.sqrt a = y^2 := by
            dsimp [a]
            rw [sqrt_cube hy0.le, show Real.sqrt y * (y * Real.sqrt y) = y*(Real.sqrt y)^2 by ring, Real.sq_sqrt hy0.le]
            ring
          rw [show (8/9-781/1000 : ℝ)*3*Real.sqrt y*Real.sqrt a =
            (8/9-781/1000 : ℝ)*3*(Real.sqrt y*Real.sqrt a) by ring, hid] at h
          dsimp [b,a]
          nlinarith only [h,h3]
    · have h2 : 2 ≤ m := by omega
      have hpred : (m : ℝ)-1 < r/16 := by linarith
      have hcut : (m:ℝ) * ((18203/20000 : ℝ)*Real.log b - 21/5) * Real.sqrt b ≤
          (8/9-781/1000 : ℝ)*r*height a := by
        by_cases hm2 : m = 2
        · have hr32 : r ≤ 32 := by rw [hm2] at hmu; norm_num at hmu; linarith
          have ht16 : t < 16 := by
            by_contra! ht
            have hE : (2900 : ℝ) ≤ Real.exp (16/2) := by
              norm_num
              have hh := Real.exp_add 4 4
              norm_num at hh
              rw [hh]
              nlinarith only [exp4_lower, sq_nonneg (Real.exp 4 - 5459/100)]
            have hh := sqrt_exp_log hy0 (show t = Real.log y by rfl) ht (by norm_num) hE
            have hmul2 := mul_le_mul_of_nonneg_right hr32 (show 0 ≤ t by linarith)
            linarith
          have hlt : Real.log b ≤ 49 := by linarith
          have hb24 : 24 ≤ Real.log b := by
            rw [← Real.log_exp 24]
            exact Real.log_le_log (Real.exp_pos _) (ha.trans hab.le)
          have hd : ((18203/20000 : ℝ)*Real.log b - 21/5) ≤ (83/100)*Real.log b := by linarith
          have hr16 : 16 < r := by rw [hm2] at hpred; norm_num at hpred; linarith
          rw [hm2]
          push_cast
          calc
            _ ≤ (2:ℝ)*((83/100)*Real.log b)*Real.sqrt b := by gcongr
            _ = ((166/100):ℝ)*height b := by unfold height; ring
            _ ≤ ((166/100):ℝ)*((1002/1000)*height a) :=
              mul_le_mul_of_nonneg_left hbr (by norm_num)
            _ = (((166/100)*(1002/1000)):ℝ)*height a := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hha.le
        · have hm3 : (3:ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
          have hrm : (32/3 : ℝ)*m ≤ r := by linarith
          calc
            _ ≤ (m:ℝ)*((18203/20000 : ℝ)*Real.log b)*Real.sqrt b := by gcongr; linarith
            _ = ((18203/20000 : ℝ)*m)*height b := by unfold height; ring
            _ ≤ ((18203/20000 : ℝ)*m)*((1002/1000)*height a) :=
              mul_le_mul_of_nonneg_left hbr (by positivity)
            _ = ((18203/20000 : ℝ)*m*(1002/1000))*height a := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hha.le
      rw [mul_assoc (8/9-781/1000 : ℝ) r, hmul] at hcut
      simpa only [mul_assoc] using hcut
  change (781/1000 : ℝ)*((b-a)/Real.log b) < _
  apply lt_of_le_of_lt _ hmesh
  apply (le_of_mul_le_mul_right ?_ hlb)
  calc
    _ = (781/1000 : ℝ)*(b-a) := by field_simp
    _ ≤ ((8/9 : ℝ)*(b-a) - (m:ℝ)*((18203/20000 : ℝ)*Real.log b-21/5)*Real.sqrt b) := by linarith
    _ = _ := by field_simp
               <;> ring

end CubeWindow
#print axioms CubeWindow.cubic_mesh_density
