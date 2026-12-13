/-
Copyright (c) 2026 the IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Transfer.Path
import Transfer.Mapping

namespace FreshTransfer
open Arm64 FreshA64

private theorem slot_agrees (k : Fin 512) : Application.slot k.val = slot k := by
  simp only [Application.slot, slot, Nat.toUInt64, UInt64.ofNat_add]
  rfl

theorem path_from_application {s f : State} (path : Application.Path s f)
    (halt : f.pc = Application.stop) (load : Application.CodeLoaded s.mem) :
    SitePath Application.stop s f := by
  induction path with
  | refl s => exact .done s halt
  | cons live edge checked tail ih =>
    obtain ⟨j,h⟩ := checked_edge _ _ load (checked tight tight_OK)
    refine .next j live h.pc h.image ?_ ?_
    · intro eq
      obtain ⟨k,addr⟩ := h.store eq
      exact ⟨k, addr.trans (slot_agrees k)⟩
    · rw [h.exec]
      exact ih halt h.loaded

theorem reaches_mono {O V : Type} [VmMeta V] {p : CpuProgram O V} {d : CpuState O V}
    {P Q : CpuState O V → Prop} (h : StepReaches p P d) (hq : ∀ t, P t → Q t) :
    StepReaches p Q d := by
  induction h with
  | here h => exact .here (hq _ h)
  | step running exists_ _ ih => exact .step running exists_ ih

def OriginalOutput {O V : Type} (s t : CpuState O V) : Prop :=
  t.pc = Application.stop.toBitVec ∧ t.regs.read 0 = 454#64 ∧
  Application.Returned (project s) (project t) ∧
  ∀ i : Fin 454, (t.mem.read64 (Application.slot i.val).toBitVec).toNat =
    Application.expected[i.val]!

/-- Byte and register frame expressed entirely with original machine observers. -/
theorem original_frame {O V : Type} {s t : CpuState O V} (h : OriginalOutput s t) :
    t.sp = s.sp ∧ t.vregs = s.vregs ∧
    (∀ r : BitVec 5, r.toNat ≠ 0 → (r.toNat < 8 ∨ 13 < r.toNat) →
      t.regs.read r = s.regs.read r) ∧
    ∀ a : BitVec 64, a.toNat < 0x420008 ∨ 0x420008 + 8*454 ≤ a.toNat →
      t.mem.read8 a = s.mem.read8 a := by
  have ret := h.2.2.1
  refine ⟨congrArg UInt64.toBitVec ret.sp, ?_, ?_, ?_⟩
  · apply VRegFile.ext
    funext r
    have he := congrFun ret.simd r.toNat
    simpa [project, VRegFile.read] using he
  · intro r hn hr
    have he := congrArg UInt64.toBitVec (ret.registers r.toNat hn hr)
    simpa [project, regs, r.isLt] using he
  · intro a ha
    exact congrArg UInt8.toBitVec (ret.frame (UInt64.ofBitVec a) ha)

private theorem returned_output {O V : Type} {d t : CpuState O V}
    (h : Application.Returned (project d) (project t)) : OriginalOutput d t := by
  refine ⟨congrArg UInt64.toBitVec h.pc, congrArg UInt64.toBitVec h.count, h, ?_⟩
  intro i
  have hi : i.val < Application.expected.length := by rw [Application.expected_length]; exact i.isLt
  have v := h.values i.val hi
  have eq := read64_bytes t.mem (Application.slot i.val).toBitVec
  have hx : (t.mem.read64 (Application.slot i.val).toBitVec).toNat =
      (FreshA64.read64 (project t).mem (Application.slot i.val)).toNat :=
    congrArg BitVec.toNat eq.symm
  exact hx.trans (v.trans (getElem!_pos Application.expected i.val hi).symm)

/-- All original states satisfying the ELF caller and mapping contract, and arbitrary SVC
    relations. Every original execution first returns the independently certified 454 words. -/
theorem original_machine_returns {O V : Type} [VmMeta V] (p : CpuProgram O V) (d : CpuState O V)
    (entry : Application.Entry (project d)) (run : d.status = .Running) (grant : Grants d.mem) :
    (∃ t, StepsUntil p (fun x => x.pc = Application.stop.toBitVec) d t ∧
      OriginalOutput d t ∧ extra t = extra d ∧ t.mem.perm = d.mem.perm) ∧
    StepReaches p (fun t => OriginalOutput d t ∧ extra t = extra d ∧
      t.mem.perm = d.mem.perm) d := by
  obtain ⟨f,ret⟩ := Application.machine_returns (project d) entry
  have path := path_from_application ret.path ret.pc entry.2.1
  obtain ⟨⟨t,steps,_,proj,frame,perm⟩,all⟩ := transport_with p agree_at Application.stop path d rfl run grant
  refine ⟨⟨t,steps,returned_output (proj ▸ ret),frame,perm⟩, reaches_mono all ?_⟩
  intro u hu
  exact ⟨returned_output (hu.2.1 ▸ ret), hu.2.2⟩

def concrete : CpuState Unit Unit := {
  os := ()
  regs := ⟨fun n => (Application.canonicalEntry.regs n.toNat).toBitVec⟩
  pc := Application.canonicalEntry.pc.toBitVec
  sp := Application.canonicalEntry.sp.toBitVec
  mem := Mem.ofFn (fun a => (producerMem (.ofBitVec a)).toBitVec) fun a =>
    if onlyCode (.ofBitVec a) then some Perm.rx else
    if onlyOutput (.ofBitVec a) then some Perm.rw else none }

set_option maxRecDepth 65536 in
theorem concrete_entry : Application.Entry (project concrete) :=
  ⟨rfl, Application.image_code, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
theorem concrete_grants : Grants concrete.mem := ⟨by decide +kernel, by decide +kernel⟩

theorem concrete_returns (p : CpuProgram Unit Unit) : StepReaches p (OriginalOutput concrete) concrete :=
  reaches_mono (original_machine_returns p concrete concrete_entry rfl concrete_grants).2
    (fun _ h => h.1)

private theorem readable_meta_unit (m : Mem Unit) (a : BitVec 64) (n : Nat) :
    m.allMetaReadable a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Mem.allMetaReadable, ih, Bool.and_true]
    unfold Mem.metaReadable
    split <;> rfl

theorem read_grants_survive (m m' : Mem Unit) (h : m'.perm = m.perm) (a : BitVec 64) (n : Nat) :
    m'.canRead a n = m.canRead a n := by
  simp only [Mem.canRead, readable_meta_unit, Bool.and_true]
  exact allPerm_congr m' m h _ a n

/-- Pure architectural RAM has no OS-dependent per-byte read filter. The 454 returned
    slots also pass the original model's read checks. -/
theorem original_checked_returns {O : Type} (p : CpuProgram O Unit) (d : CpuState O Unit)
    (entry : Application.Entry (project d)) (run : d.status = .Running) (grant : Grants d.mem)
    (readable : ∀ i : Fin 454, d.mem.canRead (Application.slot i.val).toBitVec 8 = true) :
    StepReaches p (fun t => OriginalOutput d t ∧ extra t = extra d ∧
      t.mem.perm = d.mem.perm ∧
      ∀ i : Fin 454, t.mem.canRead (Application.slot i.val).toBitVec 8 = true) d := by
  apply reaches_mono (original_machine_returns p d entry run grant).2
  intro t h
  exact ⟨h.1, h.2.1, h.2.2, fun i =>
    (read_grants_survive _ _ h.2.2 _ 8).trans (readable i)⟩

set_option maxRecDepth 65536 in
theorem concrete_read :
    ∀ i : Fin 454, concrete.mem.canRead (Application.slot i.val).toBitVec 8 = true :=
  by decide +kernel

end FreshTransfer
