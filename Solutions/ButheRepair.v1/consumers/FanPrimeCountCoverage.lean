/-
Copyright (c) 2026 Hyunsik Chae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hyunsik Chae
-/
import FanFiniteData
import FanSourceWords
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace ButheRepair.FanPomerance.Finite.Data
open ButheRepair.ThetaPV.Model ButheRepair.ThetaPV.Verified SourceWords
open RHFrontier.FinitePsiPV.Model

theorem ledger_count (n : Nat) : (ledger n).2 = (Nat.primesLE n).card := by
  induction n with
  | zero => norm_num [ledger, Nat.primesLE, Nat.primesBelow, Finset.filter_singleton]
  | succ n ih =>
    rw [ledger, Nat.primesLE_succ]
    cases n with
    | zero => norm_num [addEntry, primePowerBase, ledger, Nat.primesLE, Nat.primesBelow, Finset.filter_singleton]
    | succ n =>
      by_cases hp : Nat.Prime (n+1+1)
      · have same := (primePowerBase_eq_self_iff_prime (n+1+1) (by omega)).mpr hp
        simp only [addEntry, same, if_pos hp, ite_true, Finset.card_insert_of_notMem
          (Nat.notMem_primesLE (n+1)), ih]
      · have different : primePowerBase (n+1+1) ≠ n+1+1 :=
          fun same => hp ((primePowerBase_eq_self_iff_prime _ (by omega)).mp same)
        simpa only [addEntry, if_neg different, if_neg hp] using ih

/-- The actual C trace's retained count, rather than a second primality enumeration. -/
theorem actual_prime_count10000 : (Nat.primesLE 10000).card = 1229 := by
  have source := every_source_prefix (n := 10000) (by omega) (by omega)
  rw [← prefix10000.2] at source
  have count := congrArg Prod.snd source.2.2
  rw [ledger_count] at count
  exact count

theorem record_primes_nodup : (records.map (·.p)).Nodup := by
  have chain : (records.map (·.p)).IsChain (· < ·) := by decide +kernel
  exact (List.isChain_iff_pairwise.mp chain).nodup

theorem record_primes_length : (records.map (·.p)).length = 1229 := by
  decide +kernel

theorem coverage_finset : (records.map (·.p)).toFinset = Nat.primesLE 10000 := by
  have hs : (records.map (·.p)).toFinset ⊆ Nat.primesLE 10000 := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    have hc := of_decide_eq_true ((List.all_eq_true.mp words_checked) r hr)
    exact Nat.mem_primesLE.mpr ⟨hc.2.1,hc.1⟩
  apply Finset.eq_of_subset_of_card_le hs
  rw [List.toFinset_card_of_nodup record_primes_nodup, record_primes_length,
    actual_prime_count10000]

theorem coverage_checked : (records.map (·.p)).Perm (Nat.primesLE 10000).toList := by
  apply List.perm_of_nodup_nodup_toFinset_eq record_primes_nodup (Finset.nodup_toList _)
  simpa only [Finset.toList_toFinset] using coverage_finset
end ButheRepair.FanPomerance.Finite.Data
