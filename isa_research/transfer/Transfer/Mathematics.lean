/-
Copyright (c) 2026 the IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Transfer.Application
import ISAConsumer.Result

namespace FreshTransfer
open Arm64 FreshA64

def originalReadback {O V : Type} (t : CpuState O V) : List Nat :=
  (List.range (t.regs.read 0).toNat).map fun j =>
    (t.mem.read64 (Application.slot j).toBitVec).toNat

theorem readback_eq {O V : Type} (t : CpuState O V) :
    Application.readback (project t) = originalReadback t := by
  unfold Application.readback originalReadback
  apply List.map_congr_left
  intro i _
  exact congrArg BitVec.toNat (read64_bytes t.mem (Application.slot i).toBitVec)

def OriginalCover {O V : Type} (t : CpuState O V) : Prop :=
  ∀ {x : ℝ}, 3273 ≤ x → x < 89693 →
    ∃ p ∈ originalReadback t, Nat.Prime p ∧ x < p ∧ (p : ℝ) < x + x/125

theorem checked_order {b : Nat} (xs : List Nat) (a : Nat) (h : BinaryLCM.check a b xs = true) :
    (∀ p ∈ xs, a < p ∧ Nat.Prime p) ∧ xs.Pairwise (· < ·) := by
  induction xs generalizing a with
  | nil => simp
  | cons p ps ih =>
    simp only [BinaryLCM.check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨all,ordered⟩ := ih p h.2
    constructor
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | htail
      · exact ⟨h.1.2.1, BinaryLCM.primeTest_sound h.1.1⟩
      · exact ⟨Nat.lt_trans h.1.2.1 (all z htail).1, (all z htail).2⟩
    · exact List.pairwise_cons.mpr ⟨fun z hz => (all z hz).1, ordered⟩

def PrimeOutput {O V : Type} (t : CpuState O V) : Prop :=
  (originalReadback t).length = 454 ∧
  (∀ p ∈ originalReadback t, Nat.Prime p) ∧ (originalReadback t).Pairwise (· < ·) ∧
  OriginalCover t

theorem output_math {O V : Type} {d t : CpuState O V} (h : OriginalOutput d t) :
    PrimeOutput t := by
  have ret := h.2.2.1
  have list : originalReadback t = Application.expected := (readback_eq t).symm.trans ret.buffer
  have c := checked_order Application.expected 3273 ISAConsumer.expected_checked
  refine ⟨list ▸ Application.expected_length, ?_, list ▸ c.2, ?_⟩
  · intro p hp
    exact (c.1 p (list ▸ hp)).2
  · intro x lo hi
    rw [← readback_eq]
    exact ISAConsumer.returned_cover ret lo hi

/-- The finite prime cover comes from an actual first return. All original executions
    produce the same strict prime cover in the physically read-back output words. -/
theorem original_prime_cover {O V : Type} [VmMeta V] (p : CpuProgram O V) (d : CpuState O V)
    (entry : Application.Entry (project d)) (run : d.status = .Running) (grant : Grants d.mem) :
    (∃ t, StepsUntil p (fun x => x.pc = Application.stop.toBitVec) d t ∧
      OriginalOutput d t ∧ PrimeOutput t ∧ extra t = extra d ∧ t.mem.perm = d.mem.perm) ∧
    StepReaches p (fun t => OriginalOutput d t ∧ PrimeOutput t ∧
      extra t = extra d ∧ t.mem.perm = d.mem.perm) d := by
  obtain ⟨⟨t,steps,out,haux,hperm⟩,all⟩ := original_machine_returns p d entry run grant
  exact ⟨⟨t,steps,out,output_math out,haux,hperm⟩,
    reaches_mono all (fun _ ht => ⟨ht.1,output_math ht.1,ht.2⟩)⟩

theorem concrete_prime_cover (p : CpuProgram Unit Unit) :
    StepReaches p (fun t => PrimeOutput t ∧
      ∀ i : Fin 454, t.mem.canRead (Application.slot i.val).toBitVec 8 = true) concrete := by
  apply reaches_mono (original_checked_returns p concrete concrete_entry rfl concrete_grants concrete_read)
  exact fun _ h => ⟨output_math h.1, h.2.2.2⟩

/-- The historical extension to all sufficiently large n has precisely the same explicit
    analytic hypothesis as the consumer of the independent finite certificate. -/
theorem quantitative_of_original_return {O V : Type} {d t : CpuState O V}
    (h : OriginalOutput d t) (hd : Dusart2018.v1.proposition_5_4) (n : Nat) (hn : 10712529 ≤ n) :
    ISAConsumer.HistoricalBound n :=
  ISAConsumer.quantitative_of_return (ISAConsumer.returned_cover h.2.2.1) hd n hn

theorem quantitative_from_concrete (hd : Dusart2018.v1.proposition_5_4)
    (n : Nat) (hn : 10712529 ≤ n) : ISAConsumer.HistoricalBound n := by
  obtain ⟨⟨_,_,out,_,_⟩,_⟩ :=
    original_machine_returns (default : CpuProgram Unit Unit) concrete concrete_entry rfl concrete_grants
  exact quantitative_of_original_return out hd n hn

end FreshTransfer
