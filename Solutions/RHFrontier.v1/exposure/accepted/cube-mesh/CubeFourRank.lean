/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import IEANTN.Nodes.RHRealCubePrimes.v1.Conclusions
import Mathlib

set_option autoImplicit false
noncomputable section
namespace RHRealCubePrimes.v1

theorem fourth_successor_of_count {a b : ℝ} {n : ℕ}
    (hbase : (Nat.nth Nat.Prime n : ℝ) ≤ a)
    (hfour : 4 ≤ (IEANTN.PrimeWindows.primesBetween a b).card) :
    (Nat.nth Nat.Prime (n + 4) : ℝ) < b := by
  by_contra! hnot
  let I := Finset.Ioo n (n + 4)
  have hsub : IEANTN.PrimeWindows.primesBetween a b ⊆ I.image (Nat.nth Nat.Prime) := by
    intro p hp
    obtain ⟨hp', hpa, hpb⟩ := Finset.mem_filter.mp hp
    have hPrime : Nat.Prime p := (Nat.mem_primesLE.mp hp').2
    let i := Nat.primeCounting' p
    have hi : Nat.nth Nat.Prime i = p := Nat.nth_count hPrime
    have hnp : Nat.nth Nat.Prime n < p := by exact_mod_cast hbase.trans_lt hpa
    have hpn : p < Nat.nth Nat.Prime (n + 4) := by exact_mod_cast hpb.trans_le hnot
    have hlow : n < i := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp
      (by simpa only [hi] using hnp)
    have hhigh : i < n + 4 := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp
      (by simpa only [hi] using hpn)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_Ioo.mpr ⟨hlow, hhigh⟩, hi⟩
  have hcard : (IEANTN.PrimeWindows.primesBetween a b).card ≤ I.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hI : I.card = 3 := by simp [I, Nat.card_Ioo]
  omega

end RHRealCubePrimes.v1
