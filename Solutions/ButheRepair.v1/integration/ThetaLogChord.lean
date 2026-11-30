/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import Mathlib

/-! Logarithm chords retain the first moment of each verified prime block.
No numerical source output is assumed to have been checked in this module. -/
namespace ButheRepair.LogChord
open Real Finset

theorem log_chord_lower {a b x A B : ℝ} (ha : 0 < a) (hab : a < b)
    (hax : a ≤ x) (hxb : x ≤ b) (hA : A ≤ log a) (hB : B ≤ log b) :
    A + ((x - a) / (b - a)) * (B - A) ≤ log x := by
  let v : ℝ := (x - a) / (b - a)
  have hd : 0 < b - a := sub_pos.mpr hab
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hax) hd.le
  have hv1 : v ≤ 1 := (div_le_one hd).2 (by linarith only [hxb])
  have hbar : (1 - v) * a + v * b = x := by
    dsimp [v]
    field_simp [hd.ne']
    <;> ring
  have hc := strictConcaveOn_log_Ioi.concaveOn.2 ha (ha.trans hab)
    (sub_nonneg.mpr hv1) hv (by ring : 1 - v + v = 1)
  simp only [smul_eq_mul, hbar] at hc
  have hleft := mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hv1)
  have hright := mul_le_mul_of_nonneg_left hB hv
  calc
    A + v * (B - A) = (1 - v) * A + v * B := by ring
    _ ≤ (1 - v) * log a + v * log b := add_le_add hleft hright
    _ ≤ log x := hc

theorem finite_log_chord_sum (s : Finset ℕ) {a b A B : ℝ}
    (ha : 0 < a) (hab : a < b)
    (hmem : ∀ p ∈ s, a ≤ (p : ℝ) ∧ (p : ℝ) ≤ b)
    (hA : A ≤ log a) (hB : B ≤ log b) :
    (s.card : ℝ) * A +
      (((∑ p ∈ s, (p : ℝ)) - (s.card : ℝ) * a) / (b - a)) * (B - A) ≤
        ∑ p ∈ s, log p := by
  have hs := Finset.sum_le_sum (fun p hp =>
    log_chord_lower ha hab (hmem p hp).1 (hmem p hp).2 hA hB)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
  rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul] at hs
  exact hs

/-- Integer arithmetic used by the replacement block program, before scaling by 10^9. -/
def lowerWord (a b count moment A B : ℕ) : ℕ :=
  count * A + (moment - count * a) * (B - A) / (b - a)

theorem lowerWord_sound (s : Finset ℕ) {a b A B : ℕ}
    (ha : 0 < a) (hab : a < b) (hAB : A ≤ B)
    (hmem : ∀ p ∈ s, a ≤ p ∧ p ≤ b)
    (hA : (A : ℝ) / 1000000000 ≤ log a)
    (hB : (B : ℝ) / 1000000000 ≤ log b) :
    (lowerWord a b s.card (∑ p ∈ s, p) A B : ℝ) / 1000000000 ≤
      ∑ p ∈ s, log p := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  have hdR : (0 : ℝ) < b - a := sub_pos.mpr habR
  have hdN : 0 < b - a := Nat.sub_pos_of_lt hab
  have hmoment : s.card * a ≤ ∑ p ∈ s, p := by
    calc
      s.card * a = ∑ _p ∈ s, a := by simp
      _ ≤ ∑ p ∈ s, p := Finset.sum_le_sum (fun p hp => (hmem p hp).1)
  have hs := finite_log_chord_sum s haR habR
    (fun p hp => ⟨by exact_mod_cast (hmem p hp).1,
      by exact_mod_cast (hmem p hp).2⟩) hA hB
  let N : ℕ := ((∑ p ∈ s, p) - s.card * a) * (B - A)
  have hdiv : ((N / (b - a) : ℕ) : ℝ) ≤ (N : ℝ) / (b - a : ℕ) := by
    apply (le_div_iff₀ (by exact_mod_cast hdN : (0 : ℝ) < (b - a : ℕ))).2
    exact_mod_cast Nat.div_mul_le_self N (b - a)
  have hN : (N : ℝ) =
      ((∑ p ∈ s, (p : ℝ)) - (s.card : ℝ) * a) * ((B : ℝ) - A) := by
    simp only [N, Nat.cast_mul, Nat.cast_sub hmoment, Nat.cast_sub hAB, Nat.cast_sum]
  have hD : ((b - a : ℕ) : ℝ) = (b : ℝ) - a := Nat.cast_sub hab.le
  rw [hN, hD] at hdiv
  calc
    (lowerWord a b s.card (∑ p ∈ s, p) A B : ℝ) / 1000000000 =
        ((s.card : ℝ) * A + (N / (b - a) : ℕ)) / 1000000000 := by
      simp only [lowerWord, N, Nat.cast_add, Nat.cast_mul]
    _ ≤ ((s.card : ℝ) * A +
        (((∑ p ∈ s, (p : ℝ)) - (s.card : ℝ) * a) * ((B : ℝ) - A)) /
          ((b : ℝ) - a)) / 1000000000 :=
      div_le_div_of_nonneg_right (add_le_add le_rfl hdiv) (by norm_num)
    _ = (s.card : ℝ) * ((A : ℝ) / 1000000000) +
        (((∑ p ∈ s, (p : ℝ)) - (s.card : ℝ) * a) / ((b : ℝ) - a)) *
          ((B : ℝ) / 1000000000 - (A : ℝ) / 1000000000) := by
      field_simp [hdR.ne']
      <;> ring
    _ ≤ ∑ p ∈ s, log p := hs

theorem log_tangent_upper {a x A : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hA : log a ≤ A) : log x ≤ A + (x - a) / a := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne'] at h
  have heq : x / a - 1 = (x - a) / a := by field_simp [ha.ne']
  rw [heq] at h
  linarith only [hA, h]

theorem finite_log_tangent_sum (s : Finset ℕ) {a A : ℝ}
    (ha : 0 < a) (hmem : ∀ p ∈ s, 0 < (p : ℝ)) (hA : log a ≤ A) :
    (∑ p ∈ s, log p) ≤
      (s.card : ℝ) * A + ((∑ p ∈ s, (p : ℝ)) - (s.card : ℝ) * a) / a := by
  have hs := Finset.sum_le_sum (fun p hp => log_tangent_upper ha (hmem p hp) hA)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hs
  exact hs

def upperWord (a count moment A : ℕ) : ℕ :=
  count * A + ((moment - count * a) * 1000000000 + a - 1) / a

theorem upperWord_sound (s : Finset ℕ) {a A : ℕ}
    (ha : 0 < a) (hmem : ∀ p ∈ s, a ≤ p)
    (hA : log a ≤ (A : ℝ) / 1000000000) :
    (∑ p ∈ s, log p) ≤
      (upperWord a s.card (∑ p ∈ s, p) A : ℝ) / 1000000000 := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hmoment : s.card * a ≤ ∑ p ∈ s, p := by
    calc
      s.card * a = ∑ _p ∈ s, a := by simp
      _ ≤ ∑ p ∈ s, p := Finset.sum_le_sum (fun p hp => hmem p hp)
  have hs := finite_log_tangent_sum s haR
    (fun p hp => by exact_mod_cast (ha.trans_le (hmem p hp))) hA
  let N : ℕ := ((∑ p ∈ s, p) - s.card * a) * 1000000000
  have hceil : N ≤ (N + a - 1) / a * a := by
    have hm := Nat.mod_lt (N + a - 1) ha
    have heq := Nat.mod_add_div (N + a - 1) a
    rw [Nat.mul_comm a ((N + a - 1) / a)] at heq
    omega
  have hr : (N : ℝ) / a ≤ ((N + a - 1) / a : ℕ) := by
    apply (div_le_iff₀ haR).2
    exact_mod_cast hceil
  have hN : (N : ℝ) =
      ((∑ p ∈ s, (p : ℝ)) - (s.card : ℝ) * a) * 1000000000 := by
    simp only [N, Nat.cast_mul, Nat.cast_sub hmoment, Nat.cast_sum, Nat.cast_ofNat]
  calc
    (∑ p ∈ s, log p) ≤
        (s.card : ℝ) * ((A : ℝ) / 1000000000) +
          ((∑ p ∈ s, (p : ℝ)) - (s.card : ℝ) * a) / a := hs
    _ = ((s.card : ℝ) * A + (N : ℝ) / a) / 1000000000 := by
      rw [hN]
      field_simp [haR.ne']
      <;> ring
    _ ≤ ((s.card : ℝ) * A + ((N + a - 1) / a : ℕ)) / 1000000000 :=
      div_le_div_of_nonneg_right (add_le_add le_rfl hr) (by norm_num)
    _ = (upperWord a s.card (∑ p ∈ s, p) A : ℝ) / 1000000000 := by
      simp only [upperWord, N, Nat.cast_add, Nat.cast_mul]

#print axioms log_chord_lower
#print axioms finite_log_chord_sum
#print axioms lowerWord_sound
#print axioms log_tangent_upper
#print axioms finite_log_tangent_sum
#print axioms upperWord_sound

end ButheRepair.LogChord
