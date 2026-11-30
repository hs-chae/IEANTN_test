/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButhePackedMoments

namespace ButheRepair.PackedMoments
open Finset RamanujanPV.PackedSieveKernel RamanujanPV.PackedSieveByteCount
open RamanujanPV.PackedSieveByteWidth RamanujanPV.PackedSieveCorrect
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def lowWeighted (width bits offset : Nat) : Nat :=
  ∑ i ∈ range width, if bits.testBit i then offset + i else 0

theorem lowWeighted_eq_count_moment (width bits offset : Nat) :
    lowWeighted width bits offset = offset * lowCount width bits + lowMoment width bits := by
  unfold lowWeighted lowCount lowMoment
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases bit : bits.testBit i <;> simp [bit]

theorem lowMoment_low_byte (bits : Nat) : lowMoment 8 (bits % 256) = lowMoment 8 bits := by
  unfold lowMoment
  apply Finset.sum_congr rfl
  intro i hi
  have hi8 : i < 8 := mem_range.mp hi
  have hbit : (bits % 256).testBit i = bits.testBit i := by
    simpa [hi8] using (Nat.testBit_mod_two_pow bits 8 i)
  rw [hbit]

theorem byteWeighted_correct (k bits offset : Nat) :
    byteWeighted k bits offset = lowWeighted (8 * k) bits offset := by
  induction k generalizing bits offset with
  | zero => simp [byteWeighted, lowWeighted]
  | succ k ih =>
    rw [byteWeighted, table_correct _ (Nat.mod_lt _ (by decide)),
      byteMomentTable_correct _ (Nat.mod_lt _ (by decide)), low_byte,
      lowMoment_low_byte, ih, ← lowWeighted_eq_count_moment]
    unfold lowWeighted
    rw [show 8 * (k + 1) = 8 + 8 * k by omega, sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hbit : (bits / 256).testBit i = bits.testBit (8 + i) := by
      simpa [Nat.add_comm] using (Nat.testBit_div_two_pow (x := bits) (i := i) (n := 8))
    rw [hbit]
    simp only [Nat.add_assoc]

theorem lowWeighted_of_zero_above (count width bits offset : Nat) (hwidth : count ≤ width)
    (hbits : ∀ i, count ≤ i → bits.testBit i = false) :
    lowWeighted width bits offset = lowWeighted count bits offset := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hwidth
  unfold lowWeighted
  rw [sum_range_add]
  have hz : (∑ i ∈ range extra, if bits.testBit (count + i) then offset + (count + i) else 0) =
      (0 : Nat) := by
    apply sum_eq_zero
    intro i _
    rw [hbits (count + i) (by omega)]
    rfl
  rw [hz, Nat.add_zero]

theorem byteWeighted_exact_width (lo count bytes : Nat) (hwidth : count ≤ 8 * bytes) :
    byteWeighted bytes (primeBits lo count) lo = lowWeighted count (primeBits lo count) lo := by
  rw [byteWeighted_correct]
  exact lowWeighted_of_zero_above count (8 * bytes) _ lo hwidth
    (primeBits_support lo count)

theorem byteWeighted_ceil_width (lo count : Nat) :
    byteWeighted ((count + 7) / 8) (primeBits lo count) lo =
      lowWeighted count (primeBits lo count) lo := by
  apply byteWeighted_exact_width
  have hm := Nat.mod_lt (count + 7) (by decide : 0 < 8)
  have hd := Nat.mod_add_div (count + 7) 8
  omega

theorem prime_moment (lo count : Nat) (hlo : 2 ≤ lo) :
    byteWeighted ((count + 7) / 8) (primeBits lo count) lo =
      ∑ i ∈ range count, if Nat.Prime (lo + i) then lo + i else 0 := by
  rw [byteWeighted_ceil_width]
  unfold lowWeighted
  apply sum_congr rfl
  intro i hi
  have correct := primeBits_prime hlo (mem_range.mp hi)
  by_cases hp : Nat.Prime (lo + i)
  · have bit := correct.mpr hp
    simp [bit, hp]
  · have bit : (primeBits lo count).testBit i = false := by
      exact Bool.eq_false_iff.mpr (fun ht => hp (correct.mp ht))
    simp [bit, hp]

theorem prime_count (lo count : Nat) (hlo : 2 ≤ lo) :
    byteCount ((count + 7) / 8) (primeBits lo count) =
      ∑ i ∈ range count, if Nat.Prime (lo + i) then 1 else 0 := by
  rw [byteCount_ceil_width]
  unfold lowCount
  apply sum_congr rfl
  intro i hi
  have correct := primeBits_prime hlo (mem_range.mp hi)
  by_cases hp : Nat.Prime (lo + i)
  · have bit := correct.mpr hp
    simp [bit, hp]
  · have bit : (primeBits lo count).testBit i = false := by
      exact Bool.eq_false_iff.mpr (fun ht => hp (correct.mp ht))
    simp [bit, hp]

theorem packedSummary_correct (lo count : Nat) (hlo : 2 ≤ lo) :
    packedSummary lo count =
      (∑ i ∈ range count, if Nat.Prime (lo + i) then 1 else 0) * 100000000000000 +
      ∑ i ∈ range count, if Nat.Prime (lo + i) then lo + i else 0 := by
  dsimp only [packedSummary]
  rw [prime_count lo count hlo, prime_moment lo count hlo]

#print axioms byteWeighted_correct
#print axioms prime_moment
#print axioms prime_count
#print axioms packedSummary_correct
end ButheRepair.PackedMoments
