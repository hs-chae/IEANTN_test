import LCMClosure.ArchitecturalQuotient
import LCMClosure.DivisionMachine
import Transfer.Fetch

namespace LCMClosure.CheckedDivision
open Arm64 HOLBridge UnsignedDivision
variable {O V : Type} [VmMeta V]

/-- Division observes these architectural fields. Original VM metadata and OS
    fields can be arbitrary. No memory access is performed by the arithmetic. -/
private def core (s : CpuState O V) : BinaryLCM.Cpu where
  regs := s.regs
  vregs := s.vregs
  sp := s.sp
  pc := s.pc
  pstate := s.pstate
  mem := Mem.ofFn s.mem.read8 (fun _ => none)
  os := ()

omit [VmMeta V] in
private theorem pure (s : CpuState O V) (n m d : BitVec 5) :
    FreshA64.exec (.udiv d.toNat n.toNat m.toNat) (FreshTransfer.project s) =
      FreshTransfer.project (Division.result s (word n m d) false) := by
  have one := independent (core s) n m d
  change FreshA64.exec _ (FreshTransfer.project s) = _ at one
  apply one.trans
  obtain ⟨_,_,width,_,_,rd⟩ := original_fields n m d
  simp only [Division.result,width,rd,CpuState.writeReg]
  cases dest : Reg.fromZRBits d <;> rfl

def FetchOK (s : CpuState O V) := s.pc.toNat%4=0 ∧ s.pc.toNat+4 ≤ 2^48 ∧ s.mem.canExec s.pc 4=true
instance (s : CpuState O V) : Decidable (FetchOK s) := by unfold FetchOK; infer_instance

theorem step (s : CpuState O V) (x : FreshA64.State) (rel : ArchitecturalEq (FreshTransfer.project s) x)
    (align : Bool) (n m d : BitVec 5) (image : s.mem.read32 s.pc=word n m d) :
    FreshA64.stepIn (translatedMap s.mem align) x = if FetchOK s then
      some (FreshA64.exec (.udiv d.toNat n.toNat m.toNat) x) else none := by
  have pc : x.pc=.ofBitVec s.pc := rel.pc.symm
  have raw : FreshA64.fetch x.mem x.pc=.ofBitVec (word n m d) := by
    apply UInt32.toBitVec_inj.mp
    rw [pc,←rel.bytes]
    exact (FreshTransfer.fetch_bytes s.mem s.pc).symm.trans image
  have cond : (x.pc.toNat % 4 != 0 || !FreshA64.permitted (translatedMap s.mem align).executable x.pc 4)=false ↔
      FetchOK s := by simp [pc,executable_range,FetchOK]
  unfold FreshA64.stepIn
  rw [raw,fresh_decode]
  cases guard : (x.pc.toNat % 4 != 0 || !FreshA64.permitted (translatedMap s.mem align).executable x.pc 4) with
  | true =>
    have bad : ¬ FetchOK s := fun h => Bool.noConfusion (guard.symm.trans (cond.mpr h))
    rw [ite_eq_right bad]
    rfl
  | false =>
    rw [ite_eq_left (cond.mp guard)]
    dsimp only [Bool.false_eq_true,↓reduceIte,Bind.bind,Option.bind]
    by_cases zr : d.toNat=31 <;> simp [FreshA64.exec,FreshA64.eval,FreshA64.Effect.putX,
        FreshA64.storePermitted,zr]

omit [VmMeta V] in
theorem matched_result (s : CpuState O V) (x : FreshA64.State) (obs : ArchitecturalEq (FreshTransfer.project s) x)
    (n m d : BitVec 5) :
    ArchitecturalEq (FreshTransfer.project (Division.result s (word n m d) false))
      (FreshA64.exec (.udiv d.toNat n.toNat m.toNat) x) := by
  rw [←pure]
  exact ArchitecturalEq.executed obs (fresh_decode n m d)

theorem full (p : CpuProgram O V) (s : CpuState O V) (x : FreshA64.State)
    (obs : ArchitecturalEq (FreshTransfer.project s) x) (align : Bool)
    (n m d : BitVec 5) (image : s.mem.read32 s.pc=word n m d) :
    (∀ u, Step p s u ↔ s.status=.Running ∧ u=(if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true then
      Division.result s (word n m d) false else {s with status:=.Halted})) ∧
    (FreshA64.stepIn (translatedMap s.mem align) x = if FetchOK s then
      some (FreshA64.exec (.udiv d.toNat n.toNat m.toNat) x) else none) ∧
    ArchitecturalEq (FreshTransfer.project (Division.result s (word n m d) false))
      (FreshA64.exec (.udiv d.toNat n.toNat m.toNat) x) := by
  obtain ⟨domain,op,_⟩ := original_fields n m d
  refine ⟨?_,step s x obs align n m d image,matched_result s x obs n m d⟩
  intro u
  simpa only [Division.outcome,op] using
    Division.fullStep p s u _ domain ((FamilyMemory.fetched_bytes ..).mp image)

def Both (p : CpuProgram O V) (s : CpuState O V) (x : FreshA64.State) (align : Bool) :=
  let ind := fun v => FreshA64.stepIn (translatedMap s.mem align) x=some v
  let same := fun u v => ArchitecturalEq (FreshTransfer.project u) v
  (∀ u, Step p s u → ∃ v, ind v ∧ same u v) ∧
  (∀ v, ind v → ∃ u, Step p s u ∧ same u v)

theorem both_iff (p : CpuProgram O V) (s : CpuState O V) (x : FreshA64.State)
    (obs : ArchitecturalEq (FreshTransfer.project s) x) (align : Bool)
    (n m d : BitVec 5) (image : s.mem.read32 s.pc=word n m d) :
    Both p s x align ↔ (s.status=.Running ↔ FetchOK s) := by
  obtain ⟨dm,checked,eqv⟩ := full p s x obs align n m d image
  constructor
  · intro bi
    constructor
    · intro live
      obtain ⟨v,st,_⟩ := bi.1 _ ((dm _).mpr ⟨live,rfl⟩)
      by_contra bad
      simp [checked,bad] at st
    · intro good
      obtain ⟨u,st,_⟩ := bi.2 _ (checked.trans (ite_eq_left good))
      exact ((dm _).mp st).1
  · intro h
    by_cases good : FetchOK s
    · have live := h.mpr good
      have orig (u : CpuState O V) : Step p s u ↔ u=Division.result s (word n m d) false := by
        simpa [good.1,good.2.2,live] using dm u
      have own := checked.trans (ite_eq_left good)
      constructor
      · intro u st
        obtain rfl := (orig _).mp st
        exact ⟨_,own,eqv⟩
      · intro v st
        obtain rfl := Option.some.inj (st.symm.trans own)
        exact ⟨_,(orig _).mpr rfl,eqv⟩
    · exact ⟨fun u st => (good (h.mp ((dm _).mp st).1)).elim,fun v st => by simp [checked,good] at st⟩

end LCMClosure.CheckedDivision
