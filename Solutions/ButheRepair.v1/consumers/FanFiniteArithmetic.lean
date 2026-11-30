/-
Copyright (c) 2026 Hyunsik Chae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hyunsik Chae
-/
import FanSourceWords
import FanPomeranceRepair

/-! Kernel arithmetic postprocessing of source-executed C log words.
This is not a claim that a separate weighted Fan C checker was verified.
-/
namespace ButheRepair.FanPomerance.Finite
open Real Finset SourceWords

 def scale : Nat := 1000000000
 def ceilDiv (a b : Nat) : Nat := (a+b-1)/b
 def invHigh (l : Nat) : Nat := ceilDiv (scale^2) l
 def invLow (u : Nat) : Nat := scale^2/u

 theorem ceilDiv_sound (a b : Nat) (hb : 0 < b) : a ≤ b * ceilDiv a b := by
  unfold ceilDiv
  have hm := Nat.mod_lt (a+b-1) hb
  have hd := Nat.mod_add_div (a+b-1) b
  omega

 theorem floorDiv_sound (a b : Nat) : b * (a / b) ≤ a := by
  have h := Nat.mod_add_div a b
  omega

 theorem reciprocal_high_sound {x : ℝ} (hx : 0 < x) {l : Nat} (hl : 0 < l)
    (hbound : (l : ℝ) ≤ (scale : ℝ) * x) :
    1 / x ≤ (invHigh l : ℝ) / (scale : ℝ) := by
  have hcN := ceilDiv_sound (scale^2) l hl
  change scale^2 ≤ l * invHigh l at hcN
  have hc : (scale : ℝ)^2 ≤ (l : ℝ) * (invHigh l : ℝ) := by exact_mod_cast hcN
  have hm := mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg (invHigh l) : (0 : ℝ) ≤ _)
  apply (div_le_div_iff₀ hx (by norm_num [scale] : (0 : ℝ) < scale)).2
  norm_num [scale] at hc hm ⊢
  nlinarith

 theorem reciprocal_low_sound {x : ℝ} (hx : 0 < x) {u : Nat}
    (hbound : (scale : ℝ) * x ≤ (u : ℝ)) :
    (invLow u : ℝ) / (scale : ℝ) ≤ 1 / x := by
  have hcN := floorDiv_sound (scale^2) u
  change u * invLow u ≤ scale^2 at hcN
  have hc : (u : ℝ) * (invLow u : ℝ) ≤ (scale : ℝ)^2 := by exact_mod_cast hcN
  have hm := mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg (invLow u) : (0 : ℝ) ≤ _)
  apply (div_le_div_iff₀ (by norm_num [scale] : (0 : ℝ) < scale) hx).2
  norm_num [scale] at hc hm ⊢
  nlinarith

 theorem source_word_pos {p word : Nat} (hp : p.Prime) (hP : p ≤ 12000)
    (hw : SourceLogWord p word) : 0 < word := by
  have hb := source_log_bounds hp hP hw
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ p by exact_mod_cast hp.two_le)
  by_contra h
  have hz : word = 0 := by omega
  rw [hz] at hb
  norm_num at hb
  linarith [Real.log_two_gt_d9]

 theorem source_inverse_high {p word : Nat} (hp : p.Prime) (hP : p ≤ 12000)
    (hw : SourceLogWord p word) :
    1 / Real.log p ≤ (invHigh word : ℝ) / (scale : ℝ) := by
  apply reciprocal_high_sound (Real.log_pos (by exact_mod_cast hp.one_lt))
    (source_word_pos hp hP hw)
  simpa [scale] using (source_log_bounds hp hP hw).1

 theorem source_inverse_low {p word : Nat} (hp : p.Prime) (hP : p ≤ 12000)
    (hw : SourceLogWord p word) :
    (invLow (word+896) : ℝ) / (scale : ℝ) ≤ 1 / Real.log p := by
  apply reciprocal_low_sound (Real.log_pos (by exact_mod_cast hp.one_lt))
  simpa [scale] using (source_log_bounds hp hP hw).2

 theorem source_weight_high {p word : Nat} (hp : p.Prime) (hP : p ≤ 12000)
    (hw : SourceLogWord p word) :
    1 / ((p : ℝ) * Real.log p) ≤ (invHigh (p*word) : ℝ) / (scale : ℝ) := by
  have hl := (source_log_bounds hp hP hw).1
  have hmul := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg p : (0 : ℝ) ≤ _)
  apply reciprocal_high_sound
    (mul_pos (by exact_mod_cast hp.pos) (Real.log_pos (by exact_mod_cast hp.one_lt)))
    (Nat.mul_pos hp.pos (source_word_pos hp hP hw))
  push_cast
  norm_num [scale] at hmul ⊢
  nlinarith

 theorem real_sub_le_nat_sub (a b : Nat) : (a : ℝ) - b ≤ ((a-b : Nat) : ℝ) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
  · have h' : a ≤ b := by omega
    rw [Nat.sub_eq_zero_of_le h']
    norm_num
    exact_mod_cast h'

/-- The integer check controls epsilon*log(q), including a possible negative epsilon. -/
 theorem factor_check_sound {q word total base : Nat} (hq : q.Prime) (hQ : q ≤ 12000)
    (hw : SourceLogWord q word) {epsilon : ℝ}
    (hE : epsilon ≤ ((total-base : Nat) : ℝ) / (scale : ℝ))
    (check : (total-base) * (word+896) * 103 ≤ scale^2) :
    epsilon * Real.log q ≤ (1 / 103 : ℝ) := by
  have hd : (0 : ℝ) < scale := by norm_num [scale]
  have hl : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hb := (source_log_bounds hq hQ hw).2
  have hup : Real.log q ≤ ((word+896 : Nat) : ℝ) / (scale : ℝ) := by
    apply (le_div_iff₀ hd).2
    simpa [scale, mul_comm] using hb
  have hn : (0 : ℝ) ≤ ((total-base : Nat) : ℝ) / (scale : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hd.le
  have h1 := mul_le_mul_of_nonneg_right hE hl.le
  have h2 := mul_le_mul_of_nonneg_left hup hn
  have hc : ((total-base : Nat) : ℝ) * ((word+896 : Nat) : ℝ) * 103 ≤ (scale : ℝ)^2 :=
    by exact_mod_cast check
  have h3 : (((total-base : Nat) : ℝ) / (scale : ℝ)) *
      (((word+896 : Nat) : ℝ) / (scale : ℝ)) ≤ (1 / 103 : ℝ) := by
    norm_num [scale] at hc ⊢
    nlinarith
  exact h1.trans (h2.trans h3)

end ButheRepair.FanPomerance.Finite
