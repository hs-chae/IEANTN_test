/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButhePackedMomentMath

namespace ButheRepair.PackedMoments
open Finset
set_option autoImplicit false
set_option maxHeartbeats 0

def packingUnit : ℕ := 100000000000000

def trueCount (lo count : ℕ) : ℕ :=
  ∑ i ∈ range count, if Nat.Prime (lo + i) then 1 else 0

def trueMoment (lo count : ℕ) : ℕ :=
  ∑ i ∈ range count, if Nat.Prime (lo + i) then lo + i else 0

theorem trueCount_le_length (lo count : ℕ) : trueCount lo count ≤ count := by
  unfold trueCount
  calc
    (∑ i ∈ range count, if Nat.Prime (lo + i) then 1 else 0) ≤
        ∑ i ∈ range count, (1 : ℕ) := by
      apply sum_le_sum
      intro i _
      split_ifs <;> omega
    _ = count := by simp

theorem trueMoment_le_length_mul (lo count : ℕ) :
    trueMoment lo count ≤ count * (lo + count) := by
  unfold trueMoment
  calc
    (∑ i ∈ range count, if Nat.Prime (lo + i) then lo + i else 0) ≤
        ∑ i ∈ range count, (lo + count) := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      split_ifs <;> omega
    _ = count * (lo + count) := by simp

theorem trueMoment_lt_packingUnit (lo count : ℕ) (hhi : lo + count ≤ 10000001)
    (hlen : count ≤ 1024) : trueMoment lo count < packingUnit := by
  have h := (trueMoment_le_length_mul lo count).trans (Nat.mul_le_mul hlen hhi)
  exact h.trans_lt (by decide)

theorem packedSummary_count_moment (lo count : ℕ) (hlo : 2 ≤ lo) :
    packedSummary lo count = trueCount lo count * packingUnit + trueMoment lo count := by
  simpa only [trueCount, trueMoment, packingUnit] using packedSummary_correct lo count hlo

theorem packing_div (c m : ℕ) (hm : m < packingUnit) :
    (c * packingUnit + m) / packingUnit = c := by
  unfold packingUnit at hm ⊢
  omega

theorem packing_mod (c m : ℕ) (hm : m < packingUnit) :
    (c * packingUnit + m) % packingUnit = m := by
  unfold packingUnit at hm ⊢
  omega

/-- Both the true and claimed moment must be below the packing unit. -/
theorem decode_packed {lo count k m : ℕ} (hlo : 2 ≤ lo)
    (hhi : lo + count ≤ 10000001) (hlen : count ≤ 1024)
    (hm : m < packingUnit)
    (hword : packedSummary lo count = k * packingUnit + m) :
    trueCount lo count = k ∧ trueMoment lo count = m := by
  rw [packedSummary_count_moment lo count hlo] at hword
  have htrue := trueMoment_lt_packingUnit lo count hhi hlen
  have hc := congrArg (fun n : ℕ => n / packingUnit) hword
  have hs := congrArg (fun n : ℕ => n % packingUnit) hword
  rw [packing_div _ _ htrue, packing_div _ _ hm] at hc
  rw [packing_mod _ _ htrue, packing_mod _ _ hm] at hs
  exact ⟨hc, hs⟩

/-- This is an actual proved uint64 applicability bound, not an execution assumption. -/
theorem packedSummary_lt_u64 {lo count : ℕ} (hlo : 2 ≤ lo)
    (hhi : lo + count ≤ 10000001) (hlen : count ≤ 1024) :
    packedSummary lo count < 2^64 := by
  rw [packedSummary_count_moment lo count hlo]
  have hc := Nat.mul_le_mul_right packingUnit ((trueCount_le_length lo count).trans hlen)
  have hs := (trueMoment_le_length_mul lo count).trans (Nat.mul_le_mul hlen hhi)
  exact (Nat.add_le_add hc hs).trans_lt (by decide)

theorem recorded_bounds {lo count k m : ℕ} (hlo : 2 ≤ lo)
    (hhi : lo + count ≤ 10000001) (hlen : count ≤ 1024)
    (hm : m < packingUnit)
    (hword : packedSummary lo count = k * packingUnit + m) :
    k ≤ count ∧ m ≤ count * (lo + count) ∧ k * packingUnit + m < 2^64 := by
  obtain ⟨hc, hs⟩ := decode_packed hlo hhi hlen hm hword
  refine ⟨?_, ?_, ?_⟩
  · rw [← hc]
    exact trueCount_le_length lo count
  · rw [← hs]
    exact trueMoment_le_length_mul lo count
  · rw [← hword]
    exact packedSummary_lt_u64 hlo hhi hlen

#print axioms trueMoment_lt_packingUnit
#print axioms decode_packed
#print axioms packedSummary_lt_u64
#print axioms recorded_bounds
end ButheRepair.PackedMoments
