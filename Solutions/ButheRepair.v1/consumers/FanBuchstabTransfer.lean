/-
Copyright (c) 2026 Hyunsik Chae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hyunsik Chae
-/
import Mathlib.NumberTheory.Chebyshev
namespace ButheRepair.FanPomerance.Buchstab
open Finset

/-- Positive integers with no prime factor strictly smaller than p. -/
def RoughGE (n p : Nat) : Prop := 0 < n ∧ ∀ q, q.Prime → q ∣ n → p ≤ q
noncomputable def roughFinset (N p : Nat) : Finset Nat := by
  classical
  exact (Icc 1 N).filter (fun n => RoughGE n p)
noncomputable def PhiLE (N y : Nat) : Nat := (roughFinset N (y+1)).card
noncomputable def PhiLT (N p : Nat) : Nat := (roughFinset N p).card
noncomputable def fibre (N p : Nat) : Finset Nat :=
  (Icc 1 N).filter (fun n => Nat.minFac n = p)

theorem rough_iff_minFac {n p : Nat} :
    RoughGE n p ↔ 0 < n ∧ (n = 1 ∨ p ≤ Nat.minFac n) := by
  constructor
  · rintro ⟨hn,h⟩
    refine ⟨hn,?_⟩
    by_cases h1 : n = 1
    · exact Or.inl h1
    · exact Or.inr (h _ (Nat.minFac_prime h1) (Nat.minFac_dvd n))
  · rintro ⟨hn,h1 | hmin⟩
    · subst n
      refine ⟨by omega,?_⟩
      intro q hq hd
      have heq := Nat.eq_one_of_dvd_one hd
      exact False.elim (hq.ne_one heq)
    · refine ⟨hn,?_⟩
      intro q hq hd
      exact hmin.trans (Nat.minFac_le_of_dvd hq.two_le hd)

theorem minFac_mul_rough {p m : Nat} (hp : p.Prime) (hm : RoughGE m p) :
    Nat.minFac (p*m) = p := by
  have hn : p*m ≠ 1 := by nlinarith [hp.two_le,hm.1]
  have hrough : RoughGE (p*m) p := by
    refine ⟨Nat.mul_pos hp.pos hm.1,?_⟩
    intro q hq hd
    rcases hq.dvd_mul.mp hd with hqp | hqm
    · have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      omega
    · exact hm.2 q hq hqm
  exact Nat.le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p m))
    (hrough.2 _ (Nat.minFac_prime hn) (Nat.minFac_dvd _))

theorem quotient_rough {n p : Nat} (hn : 0 < n) (hp : p.Prime)
    (hmin : Nat.minFac n = p) : RoughGE (n/p) p := by
  have hd : p ∣ n := hmin ▸ Nat.minFac_dvd n
  have hmul : p*(n/p) = n := Nat.mul_div_cancel' hd
  refine ⟨Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos,?_⟩
  intro q hq hqd
  have hqn : q ∣ n := by
    rw [← hmul]
    exact dvd_mul_of_dvd_right hqd p
  have hm := Nat.minFac_le_of_dvd hq.two_le hqn
  simpa only [hmin] using hm

theorem fibre_card {N p : Nat} (hp : p.Prime) : (fibre N p).card = PhiLT (N/p) p := by
  classical
  unfold PhiLT
  symm
  apply Finset.card_bij (fun m _ => p*m)
  · intro m hm
    have hs := Finset.mem_filter.mp hm
    have hR : RoughGE m p := hs.2
    have hle : m ≤ N/p := (Finset.mem_Icc.mp hs.1).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by nlinarith [hp.pos,hR.1],?_⟩,
      minFac_mul_rough hp hR⟩
    have hb := (Nat.le_div_iff_mul_le hp.pos).mp hle
    simpa only [Nat.mul_comm] using hb
  · intro m hm n hn heq
    exact mul_left_cancel₀ hp.ne_zero heq
  · intro n hn
    have hs := Finset.mem_filter.mp hn
    have hpos : 0 < n := by have := (Finset.mem_Icc.mp hs.1).1; omega
    have hle : n ≤ N := (Finset.mem_Icc.mp hs.1).2
    have hd : p ∣ n := hs.2 ▸ Nat.minFac_dvd n
    have hr := quotient_rough hpos hp hs.2
    refine ⟨n/p,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr.1,?_⟩,hr⟩,?_⟩
    · exact Nat.div_le_div_right hle
    · exact Nat.mul_div_cancel' hd

/-- The actual finite Buchstab decomposition, including the integer 1. -/
theorem phi_buchstab {N y z : Nat} (hyz : y ≤ z) :
    PhiLE N y = PhiLE N z +
      ∑ p ∈ (Nat.primesLE z).filter (y < ·), PhiLT (N/p) p := by
  classical
  let W := (Nat.primesLE z).filter (y < ·)
  have split : roughFinset N (y+1) = roughFinset N (z+1) ∪ W.biUnion (fibre N) := by
    ext n
    simp only [roughFinset, fibre, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_union, Finset.mem_biUnion, rough_iff_minFac]
    constructor
    · rintro ⟨hI,hn0,hor⟩
      by_cases h1 : n = 1
      · exact Or.inl ⟨hI,hn0,Or.inl h1⟩
      · have hmin := hor.resolve_left h1
        by_cases hz : z+1 ≤ Nat.minFac n
        · exact Or.inl ⟨hI,hn0,Or.inr hz⟩
        · right
          refine ⟨Nat.minFac n,?_,hI,rfl⟩
          apply Finset.mem_filter.mpr
          exact ⟨Nat.mem_primesLE.mpr ⟨by omega,Nat.minFac_prime h1⟩,by omega⟩
    · rintro (⟨hI,hn0,hor⟩ | ⟨p,hp,hI,hmin⟩)
      · refine ⟨hI,hn0,?_⟩
        rcases hor with h1 | hlarge
        · exact Or.inl h1
        · exact Or.inr (by omega)
      · have hwindow := (Finset.mem_filter.mp hp).2
        exact ⟨hI,by omega,Or.inr (by omega)⟩
  have disjoint : Disjoint (roughFinset N (z+1)) (W.biUnion (fibre N)) := by
    apply Finset.disjoint_left.mpr
    intro n hn hU
    obtain ⟨p,hp,hnp⟩ := Finset.mem_biUnion.mp hU
    have hP := Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1
    have hm := (Finset.mem_filter.mp hnp).2
    have hR := rough_iff_minFac.mp (Finset.mem_filter.mp hn).2
    rcases hR.2 with h1 | hz
    · subst n
      simp only [Nat.minFac_one] at hm
      have := hP.2.two_le
      omega
    · omega
  have pairwise : (W : Set Nat).PairwiseDisjoint (fibre N) := by
    intro p hp r hr hne
    apply Finset.disjoint_left.mpr
    intro n hn1 hn2
    exact hne ((Finset.mem_filter.mp hn1).2.symm.trans (Finset.mem_filter.mp hn2).2)
  unfold PhiLE
  rw [split, Finset.card_union_of_disjoint disjoint, Finset.card_biUnion pairwise]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  exact fibre_card (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2

/-- Source equation (20), using the prime-left convention exactly. -/
theorem phi_left_buchstab {N q z : Nat} (hq : 0 < q) (hqz : q ≤ z) :
    PhiLT N q = PhiLE N z +
      ∑ p ∈ (Nat.primesLE z).filter (q ≤ ·), PhiLT (N/p) p := by
  have h := phi_buchstab (N := N) (y := q-1) (z := z) (by omega)
  have hqprev : q-1+1 = q := by omega
  have hs : (Nat.primesLE z).filter (q-1 < ·) = (Nat.primesLE z).filter (q ≤ ·) := by
    ext p
    simp only [Finset.mem_filter, Nat.lt_iff_add_one_le, hqprev]
  simpa only [PhiLE, hqprev, PhiLT, hs] using h

/-- Source equation (21) for actual rough-number counts, from the original c_k
bounds applied to its base and child counts. No coefficient recurrence is assumed. -/
theorem equation21 {N q z : Nat} {R c : Real} (hq : 0 < q) (hqz : q ≤ z)
    (hc : 0 ≤ c)
    (base : (PhiLE N z : Real) ≤ c * N / Real.log R)
    (children : ∀ p ∈ (Nat.primesLE z).filter (q ≤ ·),
      (PhiLT (N/p) p : Real) ≤ c * ((N/p : Nat) : Real) / Real.log p) :
    (PhiLT N q : Real) ≤ c * N * (1 / Real.log R +
      ∑ p ∈ (Nat.primesLE z).filter (q ≤ ·), 1 / ((p : Real) * Real.log p)) := by
  classical
  have child : ∀ p ∈ (Nat.primesLE z).filter (q ≤ ·),
      (PhiLT (N/p) p : Real) ≤ c * N / ((p : Real) * Real.log p) := by
    intro p hp
    have prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
    have hl : 0 < Real.log (p : Real) := Real.log_pos (by exact_mod_cast prime.one_lt)
    have hd : ((N/p : Nat) : Real) ≤ (N : Real) / p := Nat.cast_div_le
    calc
      (PhiLT (N/p) p : Real) ≤ c * ((N/p : Nat) : Real) / Real.log p := children p hp
      _ ≤ c * ((N : Real)/p) / Real.log p :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hc) hl.le
      _ = c * N / ((p : Real) * Real.log p) := by ring
  rw [phi_left_buchstab hq hqz]
  push_cast
  calc
    (PhiLE N z : Real) + ∑ p ∈ (Nat.primesLE z).filter (q ≤ ·), (PhiLT (N/p) p : Real)
      ≤ c * N / Real.log R + ∑ p ∈ (Nat.primesLE z).filter (q ≤ ·),
        c * N / ((p : Real) * Real.log p) := add_le_add base (Finset.sum_le_sum child)
    _ = c * N * (1 / Real.log R + ∑ p ∈ (Nat.primesLE z).filter (q ≤ ·),
        1 / ((p : Real) * Real.log p)) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro p hp
        ring

end ButheRepair.FanPomerance.Buchstab
