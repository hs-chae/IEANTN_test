import HintDomain
import Mathlib.Tactic.IntervalCases
import Std.Tactic.BVDecide
import Arm64.Trusted.ISA.Semantics

namespace OriginalClosure.Hint
open Arm64 HOLBridge.DeepMind

def field (w : BitVec 32) := w.extractLsb' 5 7
def bits (f : BitVec 7) : BitVec 32 := 0xd5032#20 ++ f ++ 31#5
private theorem bits_correct : ∀ f, hintWord f = bits f := by decide +kernel

/-- Independent disjoint field split of every 32-bit word. -/
theorem complete (w : BitVec 32) :
    (w &&& 0xfffff01f#32 = 0xd503201f#32) ↔ w = hintWord (field w) := by
  have inner (k : Nat) (hk : k < 7) :
      (w.extractLsb' 5 7).extractLsb' k 1 = w.extractLsb' (5+k) 1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hj' : j = 0 := by omega
    subst j
    simp [hk,Nat.add_comm]
  rw [bits_correct]
  constructor
  · intro mask
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have atBit := congrArg (fun a : BitVec 32 => a.getLsbD j) mask
    interval_cases j <;> unfold bits field <;> bv_normalize <;> simp_all
  · intro eq
    have mask : ∀ f, bits f &&& 0xfffff01f#32 = 0xd503201f#32 := by decide +kernel
    exact (congrArg (fun x => x &&& 0xfffff01f#32) eq).trans (mask _)

theorem field_roundTrip : ∀ f : BitVec 7, field (hintWord f) = f := by decide +kernel

def outside (w : BitVec 32) : Prop :=
  (w &&& 0xfffff01f#32 = 0xd503201f#32) ∧ w ≠ 0xd503201f#32 ∧ w ≠ 0xd503245f#32

/-- The remaining cell gives exactly one seven-bit immediate for each raw word. -/
theorem outside_iff (w : BitVec 32) :
    outside w ↔ ∃! f : BitVec 7, w = hintWord f ∧ f ≠ 0 ∧ f ≠ 34 := by
  have constants : ∀ f : BitVec 7,
      (hintWord f = 0xd503201f#32 ↔ f = 0) ∧ (hintWord f = 0xd503245f#32 ↔ f = 34) := by decide +kernel
  constructor
  · rintro ⟨mask, n0, n34⟩
    have raw := (complete w).mp mask
    rw [raw] at n0 n34
    refine ⟨field w, ⟨raw, fun e => n0 ((constants _).1.mpr e), fun e => n34 ((constants _).2.mpr e)⟩, ?_⟩
    intro g hg
    exact ((congrArg field hg.1).trans (field_roundTrip g)).symm
  · rintro ⟨f, ⟨rfl, n0, n34⟩, _⟩
    exact ⟨(complete _).mpr (by rw [field_roundTrip]), fun e => n0 ((constants _).1.mp e),
      fun e => n34 ((constants _).2.mp e)⟩

theorem outside_count : ((List.range 128).filter (fun f => f != 0 && f != 34)).length = 126 := by decide +kernel

theorem raw_decode (w : BitVec 32) (inPattern : w &&& 0xfffff01f#32 = 0xd503201f#32) :
    decode w = some (if field w = 0 then .nop else .hint (field w)) :=
  (congrArg decode ((complete w).1 inPattern)).trans (hint_decode_all _)

theorem original_steps (p : CpuProgram O V) [VmMeta V] (s t : CpuState O V) (w : BitVec 32)
    (image : s.mem.read32 s.pc = w) (mask : w &&& 0xfffff01f#32 = 0xd503201f#32) :
    Step p s t ↔ s.status = .Running ∧
      t = (if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true then s.advancePC else {s with status:=.Halted}) := by
  by_cases good : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true
  · have fetched : p.fetchMem s.mem s.pc = some (if field w = 0 then .nop else .hint (field w)) := by
      simp [CpuProgram.fetchMem,good.1,good.2,image,raw_decode w mask]
    rw [ite_eq_left good]
    split at fetched <;> constructor
    all_goals first
      | (intro step
         cases step with
         | exec run found nsvc =>
           rw [fetched,Option.some.injEq] at found
           exact ⟨run,found ▸ rfl⟩
         | exec_svc run found _ => simp [fetched] at found
         | halt_unmapped run found => simp [fetched] at found)
      | (rintro ⟨run,rfl⟩
         exact .exec run fetched (by simp))
  · have fetched : p.fetchMem s.mem s.pc = none := by
      by_cases a : s.pc.toNat % 4 = 0
      · have no : s.mem.canExec s.pc 4 = false := Bool.eq_false_iff.mpr (fun h => good ⟨a,h⟩)
        simp [CpuProgram.fetchMem,a,no]
      · simp [CpuProgram.fetchMem,a]
    rw [ite_eq_right good]
    constructor
    · intro step
      cases step with
      | exec _ found _ => simp [fetched] at found
      | exec_svc _ found _ => simp [fetched] at found
      | halt_unmapped run _ => exact ⟨run,rfl⟩
    · rintro ⟨run,rfl⟩; exact .halt_unmapped run fetched

end OriginalClosure.Hint
