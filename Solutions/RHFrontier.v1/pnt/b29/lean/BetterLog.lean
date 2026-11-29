/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import FastLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace PsiFast
open RHFrontier.FinitePsiPV
open Finset

def atanh3 (z : ℕ) : ℕ := Model.atanhLoop 3 z z 0 0

theorem atanh3_eq (z : ℕ) (hz : z ≤ 58823529) : atanh3 z = Model.atanhLower z := by
  rw [atanh3, Model.atanhLoop_eq_sum, Model.atanhLower_eq_sum]
  simp only [Nat.zero_add, Model.quantizedPower]
  congr 1
  apply sum_subset (range_mono (by decide : 3 ≤ 14))
  intro j hj hj'
  have h := power_mono j hz
  have hj3 : 3 ≤ j := by simpa using hj'
  have hj14 := mem_range.mp hj
  apply Nat.div_eq_of_lt
  refine lt_of_le_of_lt h ?_
  interval_cases j <;> decide

def anchor (i : ℕ) : ℕ :=
  match i with
  | 0 => 0
  | 1 => 117783035
  | 2 => 223143551
  | 3 => 318453731
  | 4 => 405465108
  | 5 => 485507815
  | 6 => 559615787
  | 7 => 628608659
  | _ => 0

noncomputable def poly14 (x : ℝ) : ℝ := ∑ i ∈ range 14, x ^ (2*i+1) / (2*(i : ℝ)+1)

theorem rational_anchor (x v : ℝ) (h0 : 0 ≤ x) (h1 : x < 1)
    (l : v / 1000000000 ≤ 2 * poly14 x)
    (u : 2 * (poly14 x + x^29 / (1-x^2)) ≤ (v+1)/1000000000) :
    v/1000000000 ≤ Real.log ((1+x)/(1-x)) ∧
    Real.log ((1+x)/(1-x)) ≤ (v+1)/1000000000 := by
  have hL := Real.sum_range_le_log_div h0 h1 14
  have hU := Real.log_div_le_sum_range_add h0 h1 14
  change poly14 x ≤ _ at hL
  change _ ≤ poly14 x + x^29/(1-x^2) at hU
  constructor <;> linarith

set_option maxHeartbeats 0 in
theorem log2_anchor :
    (693147180 : ℝ)/1000000000 ≤ Real.log 2 ∧
    Real.log 2 ≤ (693147180+1 : ℝ)/1000000000 := by
  have H := rational_anchor (1/3) 693147180 (by norm_num) (by norm_num)
    (by norm_num [poly14, sum_range_succ]) (by norm_num [poly14, sum_range_succ])
  norm_num at H ⊢
  exact H

set_option maxHeartbeats 0 in
theorem region_anchor (i : ℕ) (hi : i < 8) :
    (anchor i : ℝ)/1000000000 ≤ Real.log ((8+(i : ℝ))/8) ∧
    Real.log ((8+(i : ℝ))/8) ≤ ((anchor i : ℝ)+1)/1000000000 := by
  let x : ℝ := (i : ℝ)/(16+(i : ℝ))
  have hx : (1+x)/(1-x) = (8+(i : ℝ))/8 := by
    dsimp [x]
    have H : 0 ≤ (i : ℝ) := by positivity
    have h1 : 16 + (i : ℝ) ≠ 0 := by positivity
    have h2 : (1:ℝ)-(i : ℝ)/(16+(i : ℝ)) ≠ 0 := by
      intro h
      have hh : (i : ℝ)/(16+(i : ℝ)) = 1 := by linarith
      rw [div_eq_iff h1] at hh
      linarith
    field_simp
    ring
  rw [← hx]
  apply rational_anchor <;> dsimp [x] <;> interval_cases i <;> norm_num [anchor, poly14, sum_range_succ]

def idx (n p : ℕ) : ℕ := 8*(n-p)/p
def ra (n p : ℕ) : ℕ := 8*n-(8+idx n p)*p
def rb (n p : ℕ) : ℕ := 8*n+(8+idx n p)*p

theorem region (n p : ℕ) (hp : 0 < p) (h1 : p ≤ n) (h2 : n < 2*p) :
    idx n p < 8 ∧ ra n p + (8+idx n p)*p = 8*n ∧
    ra n p < p ∧ 0 < rb n p ∧ 17*ra n p ≤ rb n p := by
  have hi : idx n p < 8 := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    omega
  have H := Nat.mod_add_div (8*(n-p)) p
  have G := Nat.mod_lt (8*(n-p)) hp
  have E : p * (8*(n-p)/p) = idx n p * p := by rw [idx, Nat.mul_comm]
  rw [E] at H
  have E' : (8+idx n p)*p = 8*p + idx n p * p := Nat.add_mul ..
  unfold ra rb
  rw [E']
  omega

def log3 (n : ℕ) : ℕ :=
  let pe := Model.binaryScale (n+1) n 1 0
  pe.2 * 693147180 + anchor (idx n pe.1) +
    atanh3 (1000000000 * ra n pe.1 / rb n pe.1)

theorem residual_bound (a b : ℕ) (hb : 0 < b) (hab : 17*a ≤ b) :
    let z := 1000000000 * a / b
    (atanh3 z : ℝ)/1000000000 ≤ Real.log ((1+(a : ℝ)/b)/(1-(a : ℝ)/b)) ∧
    Real.log ((1+(a : ℝ)/b)/(1-(a : ℝ)/b)) ≤ ((atanh3 z : ℝ)+64)/1000000000 := by
  dsimp
  have hZ : 1000000000 * a / b ≤ 58823529 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hb).2
    omega
  rw [atanh3_eq _ hZ]
  exact LogBounds.rounded_atanh_log_bounds a b hb (by omega)

set_option maxHeartbeats 0 in
theorem log3_spec (n : ℕ) (hn : 2 ≤ n) (hN : n ≤ 16383) :
    (log3 n : ℝ)/1000000000 ≤ Real.log n ∧
    Real.log n ≤ ((log3 n : ℝ)+78)/1000000000 := by
  let pe := Model.binaryScale (n+1) n 1 0
  let p := pe.1
  let k := pe.2
  let i := idx n p
  let a := ra n p
  let b := rb n p
  obtain ⟨hpk, hp, hpn, hk⟩ := LogBounds.binaryScale_spec_16383 n hn hN
  change p = 2^k at hpk
  have hp0 : 0 < p := by rw [hpk]; positivity
  obtain ⟨hi, ha, _, hb, hab⟩ := region n p hp0 hp hpn
  change i < 8 at hi
  change a + (8+i)*p = 8*n at ha
  change 0 < b at hb
  change 17*a ≤ b at hab
  have hh : b = 8*n + (8+i)*p := rfl
  have ha' := congrArg (fun m : ℕ => (m : ℝ)) ha
  have hh' := congrArg (fun m : ℕ => (m : ℝ)) hh
  push_cast at ha' hh'
  have hbp : (0:ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hp' : (0:ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hi' : (0:ℝ) ≤ (i : ℝ) := by positivity
  have hn' : (0:ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hRatio : (1+(a : ℝ)/b)/(1-(a : ℝ)/b) = (8*(n : ℝ))/((8+(i : ℝ))*p) := by
    have E : (b : ℝ) - a = 2*((8+(i : ℝ))*p) := by linarith
    have C : (1:ℝ) - (a : ℝ)/b ≠ 0 := by
      rw [show (1:ℝ)-(a : ℝ)/b = ((b : ℝ)-a)/b by field_simp]
      rw [E]
      exact ne_of_gt (by positivity)
    have G : (8+(i : ℝ))*p ≠ 0 := by positivity
    calc
      _ = ((b : ℝ)+a)/((b : ℝ)-a) := by
        have H : (b : ℝ) - a ≠ 0 := by rw [E]; positivity
        rw [show (1:ℝ)+(a : ℝ)/b = ((b : ℝ)+a)/b by field_simp,
          show (1:ℝ)-(a : ℝ)/b = ((b : ℝ)-a)/b by field_simp]
        field_simp
      _ = _ := by
        rw [E, show (b : ℝ)+a=16*(n : ℝ) by linarith]
        field_simp
        <;> ring
  have hRpos : 0 < (1+(a : ℝ)/b)/(1-(a : ℝ)/b) := by rw [hRatio]; positivity
  have hReconstruct : (n : ℝ) =
      ((p : ℝ) * ((8+(i : ℝ))/8)) * ((1+(a : ℝ)/b)/(1-(a : ℝ)/b)) := by
    rw [hRatio]
    have G : (8+(i : ℝ))*p ≠ 0 := by positivity
    field_simp
    <;> ring
  have hLog : Real.log (n : ℝ) = (k : ℝ)*Real.log 2 +
      Real.log ((8+(i : ℝ))/8) + Real.log ((1+(a : ℝ)/b)/(1-(a : ℝ)/b)) := by
    conv => lhs; rw [hReconstruct]
    rw [Real.log_mul (by positivity) hRpos.ne', Real.log_mul hp'.ne' (by positivity)]
    rw [hpk, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  obtain ⟨h0,h1⟩ := log2_anchor
  have hk' : (k : ℝ) ≤ 13 := by exact_mod_cast hk
  have hkl := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ (k : ℝ))
  have hku := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (k : ℝ))
  obtain ⟨hl,hu⟩ := region_anchor i hi
  obtain ⟨hr,hs⟩ := residual_bound a b hb hab
  change ((k*693147180 + anchor i + atanh3 (1000000000 * a / b) : ℕ) : ℝ)/1000000000 ≤ _ ∧
    _ ≤ (((k*693147180 + anchor i + atanh3 (1000000000 * a / b) : ℕ) : ℝ)+78)/1000000000
  push_cast
  rw [hLog]
  constructor <;> linarith

end PsiFast
