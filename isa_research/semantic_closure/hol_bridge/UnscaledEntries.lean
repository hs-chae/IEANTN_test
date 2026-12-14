import UnscaledComparison

namespace HOLBridge.Physical.UnscaledRow
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.FamilyMemory (bytesAt ready ready_iff fetched_bytes)
open HOLBridge.Unscaled (word address)

def isLoad : Shared → Bool | .narrow _ sg b => sg || b | .wide _ b => b
def length : Shared → Nat | .narrow h _ _ => NarrowMemory.length h | .wide w _ => RegisterOffset.width w

private theorem allowed [VmMeta Meta] (a : Shared) (s : CpuState O Meta) (ea : BitVec 64) :
    Unscaled.allowed (code a) s ea=(if isLoad a then s.mem.canRead ea (length a) else s.mem.canWrite ea (length a)) := by
  cases a <;> rfl

theorem matched_entries (arch : Arch) (seed : CpuState O Unit) (hist : History) (a : Shared)
    (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (img : bytesAt arch (word (code a) n i d))
    (align : arch.pc.toNat%4=0) (run : seed.status=.Running) :
    (∃ y : CpuState O Unit, Related (⟨arch,hist⟩ : State) y ∧ y.status=.Running ∧ y.pc.toNat%4=0 ∧
      y.mem.read32 y.pc=word (code a) n i d ∧ y.mem.canExec y.pc 4=true ∧
      checkRegSPAligned y (Reg.fromSPBits n)=true ∧ Unscaled.allowed (code a) y (address arch n i)=true) ↔
      ready arch n ∧ (isLoad a=false → SiteMemory.separateFor (length a) arch.pc (address arch n i)) := by
  constructor
  · rintro ⟨y,rel,_,_,_,ex,sp,data⟩
    change arch=dm y at rel
    subst arch
    refine ⟨(ready_iff ..).mpr sp,?_⟩
    intro op
    rw [allowed,op] at data
    exact SiteMemory.writable_disjoint_for _ y.mem y.pc _ ex data
  · rintro ⟨sp,disjoint⟩
    have avail : ∃ y : CpuState O Unit, dm y=arch ∧ y.status=seed.status ∧ y.mem.canExec arch.pc 4=true ∧
        Unscaled.allowed (code a) y (address arch n i)=true := by
      cases op : isLoad a
      · simpa only [allowed,op,Bool.false_eq_true,↓reduceIte] using
          (SiteMemory.store_permission_coverage_for _ arch seed _).mpr (disjoint op)
      · simpa only [allowed,op,↓reduceIte] using
          SiteMemory.load_permission_coverage_for (length a) arch seed (address arch n i)
    obtain ⟨y,form,status,ex,data⟩ := avail
    subst arch
    exact ⟨y,rfl,status.trans run,align,(fetched_bytes ..).mpr img,ex,(ready_iff ..).mp sp,data⟩

theorem observations (p : Program) (s u : Arm64.State) (hist : History) (t : State)
    (a : Shared) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5)
    (img : bytesAt (dm s) (word (code a) n i d)) (st : rowStep ⟨dm s,hist⟩ t) :
    let ea := address (dm s) n i
    (ready (dm s) n → t.history=event (code a) ea::hist) ∧
    stepEffects p s u=.pc s.pc :: (if s.mem.canExec s.pc 4=true then Unscaled.trace (code a) n i s u else []) := by
  have facts := (native_total a n i d s hist t img).mp st
  have live : Unscaled.reserved (code a)=false := by cases a <;> rfl
  refine ⟨fun sp => congrArg NativeFields.history (facts.2 sp),?_⟩
  simpa only [Unscaled.enabled,live,facts.1,true_and,and_true] using
    Unscaled.fullTrace p s u (code a) n i d ((fetched_bytes ..).mpr img)

/-- When Rn and Rt coincide, every supported unscaled encoding still decodes,
    including each store. The source load/store acts on the old register
    value before any effect on Rt. -/
theorem same_register (a : Shared) (n : BitVec 5) (i : BitVec 9) :
    decode (word (code a) n i n)=some (Unscaled.inst (code a) n i n) := by
  rw [Unscaled.decode_word,Unscaled.some_iff]
  cases a <;> rfl

/-- The early PRFUM decoder emits its zero-length memory read even when data
    access is denied. Its signed imm9 address wraps in the original word. -/
theorem prefetch_event (p : Program) (s u : Arm64.State) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5)
    (img : bytesAt (dm s) (word (.outside true false) n i d))
    (ok : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true) :
    (Step p s u ↔ s.status=.Running ∧ u=s.advancePC) ∧ stepEffects p s u=[.pc s.pc,.memRead (address (dm s) n i) 0] := by
  have ex : Unscaled.enabled (.outside true false) s := ⟨ok.1,ok.2,rfl⟩
  have raw := (fetched_bytes ..).mpr img
  exact ⟨by simpa only [ite_eq_left ex,Unscaled.accepted,Unscaled.hint,↓reduceIte] using Unscaled.fullStep p s u (.outside true false) n i d raw,
    by simpa only [ite_eq_left ex,Unscaled.trace,Unscaled.hint,↓reduceIte] using Unscaled.fullTrace p s u (.outside true false) n i d raw⟩

theorem independent (k : Unscaled.Kind) (n d n' d' : BitVec 5) (i i' : BitVec 9) :
    Unscaled.kind (word k n i d)=Unscaled.kind (word k n' i' d') :=
  (Unscaled.fields ..).1.trans (Unscaled.fields ..).1.symm

def words (accept : Unscaled.Kind → Bool) : Nat :=
  ((List.range 2048).countP fun x =>
      let r := BitVec.ofNat 11 x ++ 0#9 ++ 0#2 ++ 0#5 ++ 0#5
      decide (Unscaled.domain r) && accept (Unscaled.kind r)) * 2^19

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem counts : words (fun _ => true)=8388608 ∧ words (fun k => !isOutside k)=6291456 ∧
    words isOutside=2097152 ∧ words (fun k => decide (k=.outside false false))=524288 ∧
    words (fun k => decide (k=.outside true false))=524288 ∧ words Unscaled.reserved=1048576 ∧
    words (fun k => decide (k≠.outside true false))=7864320 := by decide +kernel

#print axioms counts
#print axioms independent
#print axioms matched_entries
#print axioms observations
#print axioms same_register
#print axioms prefetch_event
end HOLBridge.Physical.UnscaledRow
