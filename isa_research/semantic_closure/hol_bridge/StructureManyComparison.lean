import StructureManyTransfer
import StructureManyAction
import StructureGraph

namespace HOLBridge.Physical.StructureMany
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.FamilyMemory (bytesAt ready ready_iff fetched_bytes)
open RegMemory (fetchWord fetchWord_iff)
set_option maxHeartbeats 3000000

def choose (q : Bool) (op : BitVec 4) : Shape :=
  if op=2 then (if q then .q4 else .d4) else if op=6 then (if q then .q3 else .d3) else .q2

def accepted (q : Bool) (op : BitVec 4) := wide (choose q op)=q ∧ opcode (choose q op)=op
instance (q : Bool) (op : BitVec 4) : Decidable (accepted q op) := inferInstanceAs (Decidable (_ ∧ _))
abbrev shapeAt (r : BitVec 32) := choose (r.getLsbD 30) (r.extractLsb' 12 4)
abbrev domain (r : BitVec 32) := StructureMemory.domain r ∧ accepted (r.getLsbD 30) (r.extractLsb' 12 4)

theorem chosen (sh : Shape) : choose (wide sh) (opcode sh)=sh := by cases sh <;> rfl

theorem fields (sh : Shape) (ld wb : Bool) (n m : BitVec 5) (z : BitVec 2) (d : BitVec 5) :
    let r := word sh ld wb n m z d
    r.getLsbD 23=wb ∧ r.getLsbD 30=wide sh ∧ r.getLsbD 22=ld ∧ r.extractLsb' 12 4=opcode sh ∧
      r.extractLsb' 10 2=z ∧ r.extractLsb' 5 5=n ∧ r.extractLsb' 16 5=(if wb then m else 0) ∧
      r.extractLsb' 0 5=d := StructureOutside.fields ..

theorem complete (r : BitVec 32) (h : domain r) :
    r=word (shapeAt r) (r.getLsbD 22) (r.getLsbD 23) (r.extractLsb' 5 5) (r.extractLsb' 16 5)
      (r.extractLsb' 10 2) (r.extractLsb' 0 5) := by
  obtain ⟨tag,full⟩ := StructureOutside.complete r h.1
  have rm : (if r.getLsbD 23 then r.extractLsb' 16 5 else 0)=r.extractLsb' 16 5 := by
    rcases tag with yes|zero
    · rw [ite_eq_left yes]
    · simp [zero]
  unfold word
  rw [rm,h.2.1,h.2.2]
  exact full

def rowStep (s t : State) :=
  let r := fetchWord s.arch
  domain r ∧ graph (shapeAt r) (r.getLsbD 22) (r.getLsbD 23) (r.extractLsb' 5 5)
      (r.extractLsb' 16 5) (r.extractLsb' 0 5) s t

def originals (R : State → State → Prop) := ∀ sh ld wb, interpret (leaf sh ld wb).original R

theorem all_roots : originals rowStep := by
  intro sh ld wb
  apply (exact_original ..).mpr
  intro n m z d s t img
  obtain ⟨idx,wide,load,op,_,rn,rm,rt⟩ := fields sh ld wb n m z d
  have yes : domain (word sh ld wb n m z d) := by
    refine ⟨(instruction ..).1,?_⟩
    rw [wide,op]
    exact ⟨congrArg StructureMany.wide (chosen sh),congrArg opcode (chosen sh)⟩
  simp only [rowStep,(fetchWord_iff ..).mpr img,idx,shapeAt,wide,op,chosen,load,rn,rm,rt]
  rw [and_iff_right yes]
  cases wb <;> rfl

theorem comparison [VmMeta Meta] (sh : Shape) (ld wb : Bool) (R : State → State → Prop) (org : originals R)
    (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta) (rel : Related s y)
    (n m : BitVec 5) (z : BitVec 2) (d : BitVec 5) (img : bytesAt s.arch (word sh ld wb n m z d)) :
    ((∀ t, R s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, R s t ∧ Related t u)) ↔
      if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready s.arch n ∧ allowed sh ld n y=true
      else y.status≠.Running := by
  obtain ⟨a,h⟩ := s
  change a=dm y at rel
  subst a
  have source (t : State) := (exact_original sh ld wb R).mp (org sh ld wb) n m z d ⟨dm y,h⟩ t img
  apply StructureGraph.compare p y h n R (after sh ld wb n m d ⟨dm y,h⟩) (result sh ld wb n m d y) (allowed sh ld n y)
  · intro t
    exact (source t).trans (and_congr Iff.rfl (imp_congr_right (fun _ => eq_comm)))
  · exact fun u => total sh ld wb p y u n m z d ((fetched_bytes ..).mpr img)
  · exact projected sh ld wb n m d y h
  · exact advance .. 

theorem fetched_comparison [VmMeta Meta] (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta)
    (rel : Related s y) (ar : domain (fetchWord s.arch)) :
    let r := fetchWord s.arch
    let n := r.extractLsb' 5 5
    ((∀ t, rowStep s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, rowStep s t ∧ Related t u)) ↔
      if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready s.arch n ∧
        allowed (shapeAt r) (r.getLsbD 22) n y=true else y.status≠.Running :=
  comparison _ _ _ rowStep all_roots p s y rel _ _ _ _ ((fetchWord_iff ..).mp (complete _ ar))

theorem observations (sh : Shape) (ld wb : Bool) (p : Program) (s u : Arm64.State) (hist : History) (t : State)
    (n m : BitVec 5) (z : BitVec 2) (d : BitVec 5) (img : bytesAt (dm s) (word sh ld wb n m z d))
    (ht : rowStep ⟨dm s,hist⟩ t) :
    (ready (dm s) n → t.history=(after sh ld wb n m d ⟨dm s,hist⟩).history) ∧
    stepEffects p s u=.pc s.pc :: (if s.mem.canExec s.pc 4=true then
      StructureMemory.transferTrace true ld (wide sh) (count sh) (Reg.fromSPBits n) s u else []) := by
  have facts := ((exact_original ..).mp (all_roots sh ld wb) n m z d _ t img).mp ht
  refine ⟨fun h => congrArg NativeFields.history (facts.2 h).symm,?_⟩
  have pc : s.pc.toNat%4=0 := facts.1
  simpa only [StructureMemory.enabled,pc,true_and] using trace sh ld wb p s u n m z d ((fetched_bytes ..).mpr img)

theorem matched_entries (sh : Shape) (ld wb : Bool) (arch : Arch) (hist : History) (seed : CpuState O Unit)
    (n m : BitVec 5) (z : BitVec 2) (d : BitVec 5) (img : bytesAt arch (word sh ld wb n m z d))
    (pc : arch.pc.toNat%4=0) (run : seed.status=.Running) :
    (∃ y : CpuState O Unit, Related (⟨arch,hist⟩ : State) y ∧ y.status=.Running ∧ y.pc.toNat%4=0 ∧
      y.mem.read32 y.pc=word sh ld wb n m z d ∧ y.mem.canExec y.pc 4=true ∧
      checkRegSPAligned y (Reg.fromSPBits n)=true ∧ allowed sh ld n y=true) ↔
      ready arch n ∧ (ld=false → SiteMemory.separateFor (size sh) arch.pc (arch.regs n)) := by
  constructor
  · rintro ⟨y,rel,_,_,_,ex,sp,data⟩
    change arch=dm y at rel
    subst arch
    refine ⟨(ready_iff ..).mpr sp,?_⟩
    rintro rfl
    exact SiteMemory.writable_disjoint_for _ y.mem y.pc _ ex data
  · rintro ⟨sp,sep⟩
    have perm : ∃ y : CpuState O Unit, dm y=arch ∧ y.status=seed.status ∧ y.mem.canExec arch.pc 4=true ∧
        (if ld then y.mem.canRead (arch.regs n) (size sh) else y.mem.canWrite (arch.regs n) (size sh))=true := by
      cases ld
      · exact (SiteMemory.store_permission_coverage_for (size sh) arch seed (arch.regs n)).mpr (sep rfl)
      · exact SiteMemory.load_permission_coverage_for (size sh) arch seed (arch.regs n)
    obtain ⟨y,form,status,ex,data⟩ := perm
    subst arch
    exact ⟨y,rfl,status.trans run,pc,(fetched_bytes ..).mpr img,ex,(ready_iff ..).mp sp,data⟩

theorem census : StructureOutside.count (fun _ q op _ => decide (accepted q op))=1351680 ∧
    StructureOutside.count (fun wb q op _ => !wb && decide (accepted q op))=40960 ∧
    StructureOutside.count (fun wb q op _ => wb && decide (accepted q op))=1310720 := by decide +kernel

#print axioms all_roots
#print axioms comparison
#print axioms fetched_comparison
#print axioms observations
#print axioms matched_entries
#print axioms census
end HOLBridge.Physical.StructureMany
