import InterleavedTransfer
import InterleavedFetched

namespace HOLBridge.Physical.Interleaved
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open FamilyMemory (bytesAt ready ready_iff fetched_bytes)
open RegMemory (fetchWord fetchWord_iff)
set_option maxHeartbeats 4000000
set_option maxRecDepth 64000

def choose (wb q : Bool) (op : BitVec 4) :=
  if op=4 then (if q then Shape.q3post else .d3post) else
  if q then (if wb then .q2post else .q2base) else if wb then .d2post else .d2base

def accepted (wb q : Bool) (op : BitVec 4) (m : BitVec 5) : Prop :=
  let sh := choose wb q op
  post sh=wb ∧ wide sh=q ∧ opcode sh=op ∧ rm sh m=m
instance (wb q : Bool) (op : BitVec 4) (m : BitVec 5) : Decidable (accepted wb q op m) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
abbrev shapeAt (r : BitVec 32) := choose (r.getLsbD 23) (r.getLsbD 30) (r.extractLsb' 12 4)
abbrev elementAt (r : BitVec 32) := fromBits (r.extractLsb' 10 2)
abbrev domain (r : BitVec 32) := StructureMemory.domain r ∧
  accepted (r.getLsbD 23) (r.getLsbD 30) (r.extractLsb' 12 4) (r.extractLsb' 16 5)

theorem chosen (sh : Shape) : choose (post sh) (wide sh) (opcode sh)=sh := by cases sh <;> rfl

theorem fields (sh : Shape) (z : Element) (ld : Bool) (n m d : BitVec 5) :
    let r := word sh z ld n m d
    r.getLsbD 23=post sh ∧ r.getLsbD 30=wide sh ∧ r.getLsbD 22=ld ∧ r.extractLsb' 12 4=opcode sh ∧
      r.extractLsb' 10 2=bits z ∧ r.extractLsb' 5 5=n ∧ r.extractLsb' 16 5=rm sh m ∧
      r.extractLsb' 0 5=d := StructureOutside.fields ..

theorem complete (r : BitVec 32) (h : domain r) : r=word (shapeAt r) (elementAt r) (r.getLsbD 22)
    (r.extractLsb' 5 5) (r.extractLsb' 16 5) (r.extractLsb' 0 5) := by
  obtain ⟨_,full⟩ := StructureOutside.complete r h.1
  unfold word elementAt
  rw [bits_from,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]
  exact full

def rowStep (s t : State) :=
  let r := fetchWord s.arch
  domain r ∧ graph (shapeAt r) (elementAt r) (r.getLsbD 22) (r.extractLsb' 5 5) (r.extractLsb' 16 5)
      (r.extractLsb' 0 5) s t

def originals (R : State → State → Prop) := ∀ sh z ld, interpret (leaf sh z ld).original R

theorem all_roots : originals rowStep := by
  intro sh z ld
  apply (exact_original ..).mpr
  intro n m unused d s t img
  obtain ⟨wb,q,l,op,sz,rn,reg,rt⟩ := fields sh z ld n m d
  have inside : domain (word sh z ld n m d) := by
    refine ⟨(instruction ..).1,?_⟩
    rw [wb,q,op,reg]
    unfold accepted
    rw [chosen]
    exact ⟨rfl,rfl,rfl,by cases sh <;> rfl⟩
  simp only [rowStep,(fetchWord_iff ..).mpr img,shapeAt,elementAt,wb,q,l,op,sz,rn,reg,rt,chosen,from_bits]
  rw [and_iff_right inside]
  cases sh <;> rfl

def condition [VmMeta Meta] (sh : Shape) (z : Element) (ld : Bool) (y : CpuState O Meta) (n : BitVec 5) :=
  if legal sh z then
    if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready (dm y) n ∧ allowed sh ld n y=true
    else y.status≠.Running
  else y.status≠.Running

theorem comparison [VmMeta Meta] (sh : Shape) (z : Element) (ld : Bool) (R : State → State → Prop) (org : originals R)
    (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta) (rel : Related s y) (n m d : BitVec 5)
    (img : bytesAt s.arch (word sh z ld n m d)) :
    ((∀ t, R s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, R s t ∧ Related t u)) ↔
      condition sh z ld y n := by
  obtain ⟨a,h⟩ := s
  change a=dm y at rel
  subst a
  have src (t : State) := (exact_original ..).mp (org sh z ld) n m 0 d ⟨dm y,h⟩ t img
  have act (u : CpuState O Meta) := total sh z ld p y u n m d ((fetched_bytes ..).mpr img)
  cases hz : legal sh z
  · simp only [graph,hz,Bool.false_eq_true,↓reduceIte,iff_false] at src
    simp only [condition,hz,Bool.false_eq_true,↓reduceIte]
    constructor
    · intro bi run
      obtain ⟨t,st,_⟩ := bi.2 _ ((act _).mpr ⟨run,rfl⟩)
      exact src t st
    · intro stop
      exact ⟨fun t st => False.elim (src t st),fun u st => False.elim (stop ((act u).mp st).1)⟩
  · simp only [condition,hz,↓reduceIte]
    apply StructureGraph.compare p y h n R (after sh z ld n m d ⟨dm y,h⟩) (result sh z ld n m d y) (allowed sh ld n y)
    · intro t
      have a := src t
      simp only [graph,hz,↓reduceIte] at a
      exact a.trans (and_congr Iff.rfl (imp_congr_right (fun _ => eq_comm)))
    · intro u
      simpa only [hz,↓reduceIte] using act u
    · exact projected ..
    · exact advance ..

theorem fetched_comparison [VmMeta Meta] (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta)
    (rel : Related s y) (ar : domain (fetchWord s.arch)) :
    let r := fetchWord s.arch
    ((∀ t, rowStep s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, rowStep s t ∧ Related t u)) ↔
      condition (shapeAt r) (elementAt r) (r.getLsbD 22) y (r.extractLsb' 5 5) :=
  comparison _ _ _ rowStep all_roots p s y rel _ _ _ ((fetchWord_iff ..).mp (complete _ ar))

theorem observations (sh : Shape) (z : Element) (ld : Bool) (p : Program) (s u : Arm64.State) (hist : History)
    (t : State) (n m d : BitVec 5) (img : bytesAt (dm s) (word sh z ld n m d)) (ht : rowStep ⟨dm s,hist⟩ t) :
    legal sh z=true ∧ (ready (dm s) n → t.history=(after sh z ld n m d ⟨dm s,hist⟩).history) ∧
    stepEffects p s u=.pc s.pc :: (if s.mem.canExec s.pc 4=true then
      StructureMemory.transferTrace true ld (wide sh) (count sh) (Reg.fromSPBits n) s u else []) := by
  have facts := ((exact_original ..).mp (all_roots sh z ld) n m 0 d _ t img).mp ht
  cases hz : legal sh z
  · simp [graph,hz] at facts
  · simp only [graph,hz,↓reduceIte] at facts
    refine ⟨rfl,fun h => congrArg NativeFields.history (facts.2 h).symm,?_⟩
    have pc : s.pc.toNat%4=0 := facts.1
    simpa only [StructureMemory.enabled,hz,pc,true_and,and_true] using
      trace sh z ld p s u n m d ((fetched_bytes ..).mpr img)

private theorem permission_entries (sh : Shape) (z : Element) (ld : Bool) (arch : Arch) (hist : History) (seed : CpuState O Unit)
    (n m d : BitVec 5) (img : bytesAt arch (word sh z ld n m d))
    (pc : arch.pc.toNat%4=0) (run : seed.status=.Running) :
    (∃ y : CpuState O Unit, Related (⟨arch,hist⟩ : State) y ∧ y.status=.Running ∧ y.pc.toNat%4=0 ∧
      y.mem.read32 y.pc=word sh z ld n m d ∧ y.mem.canExec y.pc 4=true ∧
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

theorem matched_entries (sh : Shape) (z : Element) (ld : Bool) (arch : Arch) (hist : History) (seed : CpuState O Unit)
    (n m d : BitVec 5) (img : bytesAt arch (word sh z ld n m d))
    (pc : arch.pc.toNat%4=0) (run : seed.status=.Running) :
    (∃ y : CpuState O Unit, Related (⟨arch,hist⟩ : State) y ∧ y.status=.Running ∧ y.pc.toNat%4=0 ∧
      y.mem.read32 y.pc=word sh z ld n m d ∧ y.mem.canExec y.pc 4=true ∧
      checkRegSPAligned y (Reg.fromSPBits n)=true ∧ allowed sh ld n y=true ∧
      decode (y.mem.read32 y.pc)=some (inst sh z ld n m d)) ↔
      legal sh z=true ∧ ready arch n ∧ (ld=false → SiteMemory.separateFor (size sh) arch.pc (arch.regs n)) := by
  have hit := instruction sh z ld n m d
  have actual : decode (word sh z ld n m d)=(if legal sh z then some (inst sh z ld n m d) else none) :=
    (StructureMemory.decode_row _ hit.1).trans hit.2
  have entries := permission_entries sh z ld arch hist seed n m d img pc run
  constructor
  · rintro ⟨y,rel,st,aligned,raw,ex,sp,perm,dec⟩
    rw [raw,actual] at dec
    refine ⟨?_,entries.mp ⟨y,rel,st,aligned,raw,ex,sp,perm⟩⟩
    cases hz : legal sh z <;> simp_all
  · rintro ⟨ok,h⟩
    obtain ⟨y,rel,st,aligned,raw,ex,sp,perm⟩ := entries.mpr h
    exact ⟨y,rel,st,aligned,raw,ex,sp,perm,by rw [raw,actual,ite_eq_left ok]⟩

theorem census : StructureOutside.count (fun wb q op m => decide (accepted wb q op m))=557056 ∧
    StructureOutside.count (fun wb q op m => !q && decide (accepted wb q op m))/4=69632 ∧
    557056-69632=487424 := by decide +kernel

#print axioms all_roots
#print axioms comparison
#print axioms fetched_comparison
#print axioms observations
#print axioms matched_entries
#print axioms census
end HOLBridge.Physical.Interleaved
