import StructureOneAction
import StructureGraph

namespace HOLBridge.Physical.StructureOne
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.FamilyMemory (bytesAt ready ready_iff fetched_bytes)
open RegMemory (fetchWord fetchWord_iff)
set_option maxHeartbeats 3000000

abbrev domain (r : BitVec 32) := StructureMemory.domain r ∧ r.extractLsb' 12 4=7#4

theorem fields (q ld wb : Bool) (n m : BitVec 5) (z : BitVec 2) (d : BitVec 5) :
    let r := word q ld wb n m z d
    r.getLsbD 23=wb ∧ r.getLsbD 30=q ∧ r.getLsbD 22=ld ∧ r.extractLsb' 12 4=7#4 ∧
      r.extractLsb' 10 2=z ∧ r.extractLsb' 5 5=n ∧ r.extractLsb' 16 5=(if wb then m else 0) ∧
      r.extractLsb' 0 5=d := StructureOutside.fields .. 

theorem complete (r : BitVec 32) (h : domain r) :
    r=word (r.getLsbD 30) (r.getLsbD 22) (r.getLsbD 23) (r.extractLsb' 5 5) (r.extractLsb' 16 5)
      (r.extractLsb' 10 2) (r.extractLsb' 0 5) := by
  obtain ⟨tag,full⟩ := StructureOutside.complete r h.1
  rw [h.2] at full
  have rm : (if r.getLsbD 23 then r.extractLsb' 16 5 else 0)=r.extractLsb' 16 5 := by
    rcases tag with yes|zero
    · rw [ite_eq_left yes]
    · simp [zero]
  unfold word
  rw [rm]
  exact full

def rowStep (s t : State) :=
  let r := fetchWord s.arch
  domain r ∧ graph (r.getLsbD 30) (r.getLsbD 22) (r.getLsbD 23) (r.extractLsb' 5 5)
      (r.extractLsb' 16 5) (r.extractLsb' 0 5) s t

def originals (R : State → State → Prop) := ∀ q ld wb, interpret (leaf q ld wb).original R

theorem all_roots : originals rowStep := by
  intro q ld wb
  apply (exact_original ..).mpr
  intro n m z d s t img
  obtain ⟨idx,wide,load,op,_,rn,rm,rt⟩ := fields q ld wb n m z d
  have yes : domain (word q ld wb n m z d) := ⟨(instruction ..).1,op⟩
  simp only [rowStep,(fetchWord_iff ..).mpr img,idx,wide,load,rn,rm,rt]
  rw [and_iff_right yes]
  cases wb <;> rfl

theorem comparison [VmMeta Meta] (q ld wb : Bool) (R : State → State → Prop) (org : originals R)
    (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta) (rel : Related s y)
    (n m : BitVec 5) (z : BitVec 2) (d : BitVec 5) (img : bytesAt s.arch (word q ld wb n m z d)) :
    ((∀ t, R s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, R s t ∧ Related t u)) ↔
      if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready s.arch n ∧ allowed q ld n y=true
      else y.status≠.Running := by
  obtain ⟨a,h⟩ := s
  change a=dm y at rel
  subst a
  have source (t : State) := (exact_original q ld wb R).mp (org q ld wb) n m z d ⟨dm y,h⟩ t img
  apply StructureGraph.compare p y h n R (after q ld wb n m d ⟨dm y,h⟩) (result q ld wb n m d y) (allowed q ld n y)
  · intro t
    exact (source t).trans (and_congr Iff.rfl (imp_congr_right (fun _ => eq_comm)))
  · exact fun u => total q ld wb p y u n m z d ((fetched_bytes ..).mpr img)
  · exact projected q ld wb n m d y h
  · exact advance .. 

theorem fetched_comparison [VmMeta Meta] (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta)
    (rel : Related s y) (ar : domain (fetchWord s.arch)) :
    let r := fetchWord s.arch
    let n := r.extractLsb' 5 5
    ((∀ t, rowStep s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, rowStep s t ∧ Related t u)) ↔
      if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready s.arch n ∧
        allowed (r.getLsbD 30) (r.getLsbD 22) n y=true else y.status≠.Running :=
  comparison _ _ _ rowStep all_roots p s y rel _ _ _ _ ((fetchWord_iff ..).mp (complete _ ar))

theorem observations (q ld wb : Bool) (p : Program) (s u : Arm64.State) (hist : History) (t : State)
    (n m : BitVec 5) (z : BitVec 2) (d : BitVec 5) (img : bytesAt (dm s) (word q ld wb n m z d))
    (ht : rowStep ⟨dm s,hist⟩ t) :
    (ready (dm s) n → t.history=(after q ld wb n m d ⟨dm s,hist⟩).history) ∧
    stepEffects p s u=.pc s.pc :: (if s.mem.canExec s.pc 4=true then
      StructureMemory.transferTrace true ld q 1 (Reg.fromSPBits n) s u else []) := by
  have facts := ((exact_original ..).mp (all_roots q ld wb) n m z d _ t img).mp ht
  refine ⟨fun h => congrArg NativeFields.history (facts.2 h).symm,?_⟩
  have pc : s.pc.toNat%4=0 := facts.1
  simpa only [StructureMemory.enabled,pc,true_and] using trace q ld wb p s u n m z d ((fetched_bytes ..).mpr img)

theorem matched_entries (q ld wb : Bool) (arch : Arch) (hist : History) (seed : CpuState O Unit)
    (n m : BitVec 5) (z : BitVec 2) (d : BitVec 5) (img : bytesAt arch (word q ld wb n m z d))
    (pc : arch.pc.toNat%4=0) (run : seed.status=.Running) :
    (∃ y : CpuState O Unit, Related (⟨arch,hist⟩ : State) y ∧ y.status=.Running ∧ y.pc.toNat%4=0 ∧
      y.mem.read32 y.pc=word q ld wb n m z d ∧ y.mem.canExec y.pc 4=true ∧
      checkRegSPAligned y (Reg.fromSPBits n)=true ∧ allowed q ld n y=true) ↔
      ready arch n ∧ (ld=false → SiteMemory.separateFor (width q) arch.pc (arch.regs n)) := by
  constructor
  · rintro ⟨y,rel,_,_,_,ex,sp,data⟩
    change arch=dm y at rel
    subst arch
    refine ⟨(ready_iff ..).mpr sp,?_⟩
    rintro rfl
    exact SiteMemory.writable_disjoint_for _ y.mem y.pc _ ex data
  · rintro ⟨sp,sep⟩
    have perm : ∃ y : CpuState O Unit, dm y=arch ∧ y.status=seed.status ∧ y.mem.canExec arch.pc 4=true ∧
        (if ld then y.mem.canRead (arch.regs n) (width q) else y.mem.canWrite (arch.regs n) (width q))=true := by
      cases ld
      · exact (SiteMemory.store_permission_coverage_for (width q) arch seed (arch.regs n)).mpr (sep rfl)
      · exact SiteMemory.load_permission_coverage_for (width q) arch seed (arch.regs n)
    obtain ⟨y,form,status,ex,data⟩ := perm
    subst arch
    exact ⟨y,rfl,status.trans run,pc,(fetched_bytes ..).mpr img,ex,(ready_iff ..).mp sp,data⟩

theorem census : StructureOutside.count (fun _ _ op _ => op==7#4)=540672 ∧
    StructureOutside.count (fun wb _ op _ => !wb && op==7#4)=16384 ∧
    StructureOutside.count (fun wb _ op _ => wb && op==7#4)=524288 := by decide +kernel

#print axioms all_roots
#print axioms comparison
#print axioms fetched_comparison
#print axioms observations
#print axioms matched_entries
#print axioms census
end HOLBridge.Physical.StructureOne
