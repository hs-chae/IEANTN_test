import RegisterGridComparison

namespace HOLBridge.Physical.RegisterPartition
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.FamilyMemory (bytesAt ready ready_iff fetched_bytes)
open HOLBridge.RegisterGrid (valid address)
open RegisterNarrow (leaf Key)
set_option maxRecDepth 64000
set_option maxHeartbeats 3000000

theorem byte_scale (key : Key) :
    valid (leaf key).kind (leaf key).option (leaf key).scaled=false ↔
    (leaf key).half=false ∧ (leaf key).scaled=1#1 := by cases key <;> decide +kernel

theorem byte_scale_outcome (key : Key) (bad : (leaf key).half=false ∧ (leaf key).scaled=1#1)
    (p : Program) (s u : Arm64.State) (hist : History) (t : State) (n m d : BitVec 5)
    (img : bytesAt (dm s) ((leaf key).word n m d)) :
    let x := leaf key
    let ea := address x.kind x.option x.scaled (dm s) n m
    (rowStep ⟨dm s,hist⟩ t ↔ s.pc.toNat%4=0 ∧ (ready (dm s) n →
      t=⟨dm (Unscaled.result x.kind s ea d),Narrow.event x.half x.sign x.control ea::hist⟩)) ∧
    (Step p s u ↔ s.status=.Running ∧ u={s with status:=.Halted}) ∧ stepEffects p s u=[.pc s.pc] := by
  have raw := (fetched_bytes ..).mpr img
  have invalid : ¬RegisterGrid.enabled (leaf key).kind (leaf key).option (leaf key).scaled s := by
    intro en
    have q := (byte_scale key).mpr bad
    rw [en.2.2.1] at q
    contradiction
  refine ⟨narrow_total key n m d s hist t img,?_,?_⟩
  · simpa only [ite_eq_right invalid] using
      RegisterGrid.fullStep p s u (leaf key).kind (leaf key).option (leaf key).scaled n m d raw
  · simpa only [ite_eq_right invalid] using
      RegisterGrid.fullTrace p s u (leaf key).kind (leaf key).option (leaf key).scaled n m d raw

theorem matched_entries (arch : Arch) (seed : CpuState O Unit) (hist : History) (key : Key)
    (n m d : BitVec 5) (img : bytesAt arch ((leaf key).word n m d)) (align : arch.pc.toNat%4=0)
    (run : seed.status=.Running) :
    let x := leaf key
    let ea := address x.kind x.option x.scaled arch n m
    (∃ y : CpuState O Unit, Related (⟨arch,hist⟩ : State) y ∧ y.status=.Running ∧ y.pc.toNat%4=0 ∧
      y.mem.read32 y.pc=x.word n m d ∧ y.mem.canExec y.pc 4=true ∧ valid x.kind x.option x.scaled=true ∧
      checkRegSPAligned y (Reg.fromSPBits n)=true ∧ Unscaled.allowed x.kind y ea=true) ↔
      valid x.kind x.option x.scaled=true ∧ ready arch n ∧ ((x.sign || x.control)=false →
      SiteMemory.separateFor (NarrowMemory.length x.half) arch.pc ea) := by
  dsimp only
  let x := leaf key
  let ea := address x.kind x.option x.scaled arch n m
  constructor
  · rintro ⟨y,rel,_,_,_,ex,ok,sp,data⟩
    change arch=dm y at rel
    subst arch
    refine ⟨ok,(ready_iff ..).mpr sp,?_⟩
    intro store
    simp only [RegisterNarrow.Leaf.kind,Unscaled.allowed,NarrowMemory.allowed,store,Bool.false_eq_true,↓reduceIte] at data
    exact SiteMemory.writable_disjoint_for _ y.mem y.pc _ ex data
  · rintro ⟨ok,sp,disjoint⟩
    have avail : ∃ y : CpuState O Unit, dm y=arch ∧ y.status=seed.status ∧ y.mem.canExec arch.pc 4=true ∧
        Unscaled.allowed x.kind y ea=true := by
      cases op : x.sign || x.control
      · simpa only [RegisterNarrow.Leaf.kind,Unscaled.allowed,NarrowMemory.allowed,op,Bool.false_eq_true,↓reduceIte] using
          (SiteMemory.store_permission_coverage_for (NarrowMemory.length x.half) arch seed ea).mpr (disjoint op)
      · simpa only [RegisterNarrow.Leaf.kind,Unscaled.allowed,NarrowMemory.allowed,op,↓reduceIte] using
          SiteMemory.load_permission_coverage_for (NarrowMemory.length x.half) arch seed ea
    obtain ⟨y,form,status,ex,data⟩ := avail
    subst arch
    exact ⟨y,rfl,status.trans run,align,(fetched_bytes ..).mpr img,ex,ok,(ready_iff ..).mp sp,data⟩

theorem observations (p : Program) (s u : Arm64.State) (hist : History) (t : State) (key : Key)
    (n m d : BitVec 5) (img : bytesAt (dm s) ((leaf key).word n m d)) (st : rowStep ⟨dm s,hist⟩ t) :
    let x := leaf key
    let ea := address x.kind x.option x.scaled (dm s) n m
    (ready (dm s) n → t.history=Narrow.event x.half x.sign x.control ea::hist) ∧
    stepEffects p s u=.pc s.pc :: (if s.mem.canExec s.pc 4=true ∧ valid x.kind x.option x.scaled=true then
      RegisterGrid.trace x.kind n ea s u else []) := by
  have facts := (narrow_total key n m d s hist t img).mp st
  have live : Unscaled.reserved (leaf key).kind=false := rfl
  refine ⟨fun sp => congrArg NativeFields.history (facts.2 sp),?_⟩
  simpa only [RegisterGrid.enabled,live,facts.1,true_and,and_true] using
    RegisterGrid.fullTrace p s u (leaf key).kind (leaf key).option (leaf key).scaled n m d ((fetched_bytes ..).mpr img)

def nativeOK (k : Unscaled.Kind) (o : BitVec 3) (sh : BitVec 1) : Bool := match slot k o sh with
  | .missing _ => false | _ => true

def linuxOK (k : Unscaled.Kind) (o : BitVec 3) (sh : BitVec 1) := valid k o sh && !Unscaled.reserved k

/-- Each of the 256 opcode/option/scale assignments permits three independent 5-bit registers. -/
def words (p : Unscaled.Kind → BitVec 3 → BitVec 1 → Bool) :=
  ((List.range 256).countP fun j => let v := BitVec.ofNat 8 j
      p (Unscaled.classify (v.getLsbD 7) (v.getLsbD 6) (v.getLsbD 5) (v.getLsbD 4))
        (v.extractLsb' 1 3) (v.extractLsb' 0 1)) * 2^15

theorem counts : words (fun _ _ _ => true)=8388608 ∧
    words (fun k o sh => nativeOK k o sh && linuxOK k o sh)=1441792 ∧
    words (fun k o sh => nativeOK k o sh && !linuxOK k o sh)=327680 ∧
    words (fun k o sh => !nativeOK k o sh && linuxOK k o sh)=1703936 ∧
    words (fun k o sh => !nativeOK k o sh && !linuxOK k o sh)=4915200 ∧
    words (fun k _ _ => decide (Unscaled.hint k))=524288 ∧
    words (fun k o sh => !nativeOK k o sh && !decide (Unscaled.hint k))=6094848 := by decide +kernel

#print axioms byte_scale
#print axioms byte_scale_outcome
#print axioms matched_entries
#print axioms observations
#print axioms counts
end HOLBridge.Physical.RegisterPartition
