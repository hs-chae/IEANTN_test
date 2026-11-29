/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import FrontierPrimitivePack
import FrontierMomentPack
import Mathlib.Tactic

noncomputable section

namespace CubeWindow
open Finset
open scoped Nat

abbrev primes := IEANTN.PrimeWindows.primesBetween

theorem mem_primes {a b : ℝ} {p : ℕ} :
    p ∈ primes a b ↔ p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) < b := by
  simp only [IEANTN.PrimeWindows.primesBetween, mem_filter, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨_, hp⟩, ha, hb⟩
    exact ⟨hp, ha, hb⟩
  · rintro ⟨hp, ha, hb⟩
    have hb0 : 0 ≤ b := (Nat.cast_nonneg p).trans hb.le
    exact ⟨⟨(Nat.le_floor_iff hb0).2 hb.le, hp⟩, ha, hb⟩

def height (x : ℝ) : ℝ := Real.sqrt x * Real.log x

theorem height_pos {x : ℝ} (h : 1 < x) : 0 < height x :=
  mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.log_pos h)

theorem height_mono : MonotoneOn height (Set.Ici 1) := by
  intro x hx y hy hxy
  change 1 ≤ x at hx
  exact mul_le_mul (Real.sqrt_le_sqrt hxy)
    (Real.log_le_log (by linarith) hxy) (Real.log_nonneg hx) (Real.sqrt_nonneg _)

theorem pack_strict {a b : ℝ} {m : ℕ} (hm : 0 < m) (hab : a < b)
    (w : ℝ → ℝ → ℝ)
    (hw : ∀ i : ℕ, i < m →
      w (a + i * ((b-a)/m)) (a + (i+1 : ℝ) * ((b-a)/m)) <
        ((primes (a + i * ((b-a)/m)) (a + (i+1 : ℝ) * ((b-a)/m))).card : ℝ)) :
    (∑ i ∈ range m, w (a + i * ((b-a)/m)) (a + (i+1 : ℝ) * ((b-a)/m))) <
      ((primes a b).card : ℝ) := by
  let L : ℝ := (b-a)/m
  let f : ℕ → ℝ := fun i => a + i * L
  have hL : 0 < L := div_pos (sub_pos.2 hab) (by exact_mod_cast hm)
  have hmono : Monotone f := fun i j hij => by
    dsimp [f]
    gcongr
  have hfm : f m = b := by
    dsimp [f, L]
    have h : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [mul_div_cancel₀ _ h]
    ring
  have hf0 : f 0 = a := by simp [f]
  let P : ℕ → Finset ℕ := fun i => primes (f i) (f (i+1))
  have hdis : (↑(range m) : Set ℕ).PairwiseDisjoint P := by
    intro i _ j _ hij
    change Disjoint (P i) (P j)
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have hi := mem_primes.1 hpi
    have hj := mem_primes.1 hpj
    rcases lt_or_gt_of_ne hij with h | h
    · have hh := hmono (Nat.succ_le_of_lt h)
      linarith [hi.2.2, hj.2.1]
    · have hh := hmono (Nat.succ_le_of_lt h)
      linarith [hi.2.1, hj.2.2]
  have hsub : (range m).biUnion P ⊆ primes a b := by
    intro p hp
    obtain ⟨i, hi, hip⟩ := mem_biUnion.1 hp
    have h1 : a ≤ f i := hf0 ▸ hmono (Nat.zero_le i)
    have h2 : f (i+1) ≤ b := hfm ▸ hmono (Nat.succ_le_of_lt (mem_range.1 hi))
    obtain ⟨hpp, hpa, hpb⟩ := mem_primes.1 hip
    exact mem_primes.2 ⟨hpp, h1.trans_lt hpa, hpb.trans_le h2⟩
  have hcard := card_le_card hsub
  rw [card_biUnion hdis] at hcard
  have hlt : (∑ i ∈ range m, w (f i) (f (i+1))) < ∑ i ∈ range m, ((P i).card : ℝ) := by
    apply sum_lt_sum_of_nonempty (⟨0, mem_range.2 hm⟩ : (range m).Nonempty)
    intro i hi
    simpa [P, f, L] using hw i (mem_range.1 hi)
  simpa [f,L] using hlt.trans_le (by exact_mod_cast hcard :
    (∑ i ∈ range m, ((P i).card : ℝ)) ≤ ((primes a b).card : ℝ))

theorem octic_mesh (ho : PrimeInterval.v4.optimized_strict_family)
    {a b : ℝ} {m : ℕ} (ha : Real.exp 24 ≤ a) (hab : a < b) (hm : 0 < m)
    (hmin : (103/100 : ℝ) * height b ≤ (b-a)/m)
    (hmax : (b-a)/m ≤ 16 * height a) :
    (8/9 : ℝ) * (b-a)/Real.log b -
      m * ((18203/20000 : ℝ) * Real.sqrt b - (21/5 : ℝ) * Real.sqrt b / Real.log b)
      < ((primes a b).card : ℝ) := by
  let L : ℝ := (b-a)/m
  let f : ℕ → ℝ := fun i => a + i*L
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hL : 0 < L := div_pos (sub_pos.2 hab) hmR
  have ha1 : 1 < a := (Real.one_lt_exp_iff.2 (by norm_num : (0:ℝ)<24)).trans_le ha
  have hb1 := ha1.trans hab
  have hlb := Real.log_pos hb1
  have hcost : 0 ≤ (18203/20000 : ℝ) - (21/5 : ℝ) / Real.log b := by
    have hb24 : 24 ≤ Real.log b := by
      rw [← Real.log_exp 24]
      exact Real.log_le_log (Real.exp_pos _) (ha.trans hab.le)
    apply sub_nonneg.mpr
    rw [div_le_iff₀ hlb]
    linarith
  have hstep : ∀ i : ℕ, i < m →
      (8/9 : ℝ) * L/Real.log b -
        ((18203/20000 : ℝ) * Real.sqrt b - (21/5 : ℝ) * Real.sqrt b / Real.log b) <
          ((primes (f i) (f (i+1))).card : ℝ) := by
    intro i hi
    have haf : a ≤ f i := by
      dsimp [f]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL.le)
    have hfb : f i ≤ b := by
      dsimp [f]
      have hil : (i : ℝ) ≤ m := by exact_mod_cast hi.le
      calc
        a + i*L ≤ a + m*L := by gcongr
        _ = b := by dsimp [L]; rw [mul_div_cancel₀ _ hmR.ne']; ring
    have hf1 := ha1.trans_le haf
    have hhf := height_pos hf1
    let C := L / height (f i)
    have hC : C ∈ Set.Icc (103/100) 16 := by
      constructor
      · change (103/100 : ℝ) ≤ L / height (f i)
        rw [le_div_iff₀ hhf]
        exact (mul_le_mul_of_nonneg_left (height_mono hf1.le hb1.le hfb)
          (by norm_num)).trans hmin
      · change L / height (f i) ≤ 16
        rw [div_le_iff₀ hhf]
        exact hmax.trans (mul_le_mul_of_nonneg_left (height_mono ha1.le hf1.le haf) (by norm_num))
    have hCL : C * Real.sqrt (f i) * Real.log (f i) = L := by
      rw [mul_assoc]
      exact div_mul_cancel₀ L hhf.ne'
    have hh := ho C hC (f i) (ha.trans haf)
    rw [hCL] at hh
    have hend : f i + L = f (i+1) := by simp [f, Nat.cast_add]; ring
    rw [hend] at hh
    have hloga := Real.log_pos hf1
    have hlogle := Real.log_le_log (by linarith : 0 < f i) hfb
    have hcore : C * Real.sqrt (f i) = L / Real.log (f i) := by
      apply (eq_div_iff hloga.ne').2
      exact hCL
    have hl1 : L / Real.log b ≤ L / Real.log (f i) :=
      div_le_div_of_nonneg_left hL.le hloga hlogle
    have hl2 : (18203/20000 : ℝ) - (21/5 : ℝ) / Real.log (f i) ≤
        (18203/20000 : ℝ) - (21/5 : ℝ) / Real.log b := by
      linarith [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 21/5) hloga hlogle]
    have hl3 := mul_le_mul hl2 (Real.sqrt_le_sqrt hfb) (Real.sqrt_nonneg _) hcost
    have hcomp : (8/9 : ℝ) * L/Real.log b -
        ((18203/20000 : ℝ) * Real.sqrt b - (21/5 : ℝ) * Real.sqrt b / Real.log b) ≤
        ((8/9 : ℝ) * C - 18203/20000 + 21/5 / Real.log (f i)) * Real.sqrt (f i) := by
      rw [show ((8/9 : ℝ) * C - 18203/20000 + 21/5 / Real.log (f i)) * Real.sqrt (f i) =
        (8/9 : ℝ) * (C * Real.sqrt (f i)) -
          (18203/20000 - 21/5 / Real.log (f i)) * Real.sqrt (f i) by ring, hcore]
      calc
        _ = (8/9 : ℝ) * (L/Real.log b) -
             (18203/20000 - 21/5 / Real.log b) * Real.sqrt b := by ring
        _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_left hl1 (by norm_num)) hl3
    exact hcomp.trans_lt hh
  have hp := pack_strict hm hab (fun _ _ => (8/9 : ℝ) * L/Real.log b -
    ((18203/20000 : ℝ) * Real.sqrt b - (21/5 : ℝ) * Real.sqrt b / Real.log b))
    (by simpa [f,L] using hstep)
  simp only [sum_const, card_range, nsmul_eq_mul] at hp
  convert hp using 1
  dsimp [L]
  field_simp

end CubeWindow

#print axioms CubeWindow.octic_mesh
