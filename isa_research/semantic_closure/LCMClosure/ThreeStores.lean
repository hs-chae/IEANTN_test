import LCMClosure.RawStep
import RowSimulation

namespace LCMClosure.ThreeStores
open Arm64 HOLBridge.StatePorts
open HOLBridge.SiteMemory (History)
open HOLBridge.RegisterOffset (nativeStep)

theorem address (d : CpuState O V) (n m : BitVec 5) (k : Bool) :
    HOLBridge.RegisterOffset.address true k (dm d) n m = Store.address d n m k := by
  unfold HOLBridge.RegisterOffset.address HOLBridge.RegisterOffset.offset Store.address
  rw [HOLBridge.FamilyMemory.base_read,HOLBridge.FamilyMemory.zr_read]
  cases k <;> rfl

/-- All three successor sets, with arbitrary related independent state and
    arbitrary prior original history. No successor or agreement hypothesis is
    an input. The native destination includes its event and whole byte memory. -/
theorem common [VmMeta V] (p : CpuProgram O V) (d : CpuState O V) (x : FreshA64.State)
    (h : History E) (obs : ArchitecturalEq (FreshTransfer.project d) x)
    (align : Bool) (n m t : BitVec 5) (k : BitVec 1)
    (bytes : d.mem.read32 d.pc = Store.word n m t k) (running : d.status=.Running)
    (pc : d.pc.toNat%4=0) (pcRange : d.pc.toNat+4 ≤ 2^48) (fetch : d.mem.canExec d.pc 4=true)
    (base : n ≠ 31#5) (da : align=false ∨ (Store.address d n m (k.getLsbD 0)).toNat%8=0)
    (range : (Store.address d n m (k.getLsbD 0)).toNat+8 ≤ 2^48)
    (data : d.mem.canWrite (Store.address d n m (k.getLsbD 0)) 8=true) :
    ∃ (y : CpuState O V) (z : FreshA64.State) (w : NativeFields (History E)),
      (∀ t', Step p d t' ↔ t'=y) ∧
      (∀ t', nativeStep true false n m t (k.getLsbD 0) ⟨dm d,h⟩ t' ↔ t'=w) ∧
      (∀ t', FreshA64.stepIn (translatedMap d.mem align) x = some t' ↔ t'=z) ∧
      Related w y ∧ ArchitecturalEq (FreshTransfer.project y) z ∧
      w.history = .inl (HOLBridge.RegisterOffset.access true false (Store.address d n m (k.getLsbD 0))) :: h ∧
      y.status=.Running ∧ y.mem.perm=d.mem.perm ∧ FreshTransfer.extra y=FreshTransfer.extra d := by
  obtain ⟨y,z,dmStep,indStep,indRel,status,frame,perms⟩ :=
    Store.common_successors p d x obs align n m t k bytes running pc pcRange fetch base da range data
  have image : HOLBridge.FamilyMemory.bytesAt (dm d) (HOLBridge.FamilyMemory.rowWord true false n m t k) :=
    (HOLBridge.FamilyMemory.fetched_bytes d _).mp bytes
  have ready : HOLBridge.FamilyMemory.ready (dm d) n := fun bad => (base bad).elim
  have grant : HOLBridge.RegisterOffset.allowed true false d
      (HOLBridge.RegisterOffset.address true (k.getLsbD 0) (dm d) n m)=true := by
    rw [address]; exact data
  obtain ⟨w,st,rel⟩ := (HOLBridge.RegisterOffset.outcomes p (⟨dm d,h⟩ : NativeFields (History E))
    d true false n m t k rfl image running pc fetch ready grant).2 y ((dmStep y).mpr rfl)
  have all := HOLBridge.RegisterOffset.native_total true false n m t (k.getLsbD 0) d h
  have dest := ((all w).mp st).2 ready
  refine ⟨y,z,w,dmStep,?_,?_,rel,indRel,?_,status,perms,frame⟩
  · intro u
    exact ⟨fun su => (((all u).mp su).2 ready).trans dest.symm,fun eq => eq ▸ st⟩
  · intro s
    rw [indStep,Option.some.injEq,eq_comm]
  · rw [dest,←address]

end LCMClosure.ThreeStores
