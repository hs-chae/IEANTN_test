import StructureOneComparison
import InterleavedComparison
import StructureManyComparison

namespace HOLBridge.Physical.StructureRow
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open FamilyMemory (bytesAt ready fetched_bytes)
open RegMemory (fetchWord fetchWord_iff)
set_option maxHeartbeats 4000000
set_option maxRecDepth 64000

inductive Mode where | outside | one | many | interleaved deriving DecidableEq

def locate (r : BitVec 32) : Mode :=
  if StructureOutside.outside r then .outside else if r.extractLsb' 12 4=7#4 then .one
  else if StructureMany.accepted (r.getLsbD 30) (r.extractLsb' 12 4) then .many else .interleaved

theorem modes (r : BitVec 32) (h : StructureMemory.domain r) :
    (locate r=.outside ↔ StructureOutside.outside r=true) ∧
    (locate r=.one ↔ StructureOne.domain r) ∧ (locate r=.many ↔ StructureMany.domain r) ∧
    (locate r=.interleaved ↔ Interleaved.domain r) := by
  obtain ⟨tag,rep⟩ := StructureOutside.complete r h
  have out := (congrArg StructureOutside.outside rep).trans (StructureOutside.outside_iff ..)
  unfold locate StructureOne.domain StructureMany.domain Interleaved.domain
  rw [out]
  simp only [and_iff_right h]
  exact (by decide +kernel : ∀ (wb q : Bool) (op : BitVec 4) (m : BitVec 5), wb=true ∨ m=0 →
    let out := !StructureOutside.acceptedSelector wb q op m
    let selected : Mode := if out then .outside else if op=7#4 then .one else if StructureMany.accepted q op then .many else .interleaved
    (selected=.outside ↔ out=true) ∧ (selected=.one ↔ op=7#4) ∧ (selected=.many ↔ StructureMany.accepted q op) ∧
    (selected=.interleaved ↔ Interleaved.accepted wb q op m)) _ _ _ _ tag

def rowStep (s t : State) := match locate (fetchWord s.arch) with
  | .outside => False | .one => StructureOne.rowStep s t | .many => StructureMany.rowStep s t
  | .interleaved => Interleaved.rowStep s t

def originals (R : State → State → Prop) := StructureOutside.originals R ∧ StructureOne.originals R ∧
  StructureMany.originals R ∧ Interleaved.originals R

theorem all_roots : originals rowStep := by
  refine ⟨?_,?_,?_,?_⟩
  · intro g
    apply (StructureOutside.exact_original ..).mpr
    rintro r s t ⟨m,img⟩ act
    have out := (StructureOutside.covered ..).mpr ⟨g,m⟩
    simp [rowStep,locate,(fetchWord_iff ..).mpr img,out] at act
  · intro q ld wb
    apply (StructureOne.exact_original ..).mpr
    intro n m z d s t img
    have field := StructureOne.fields q ld wb n m z d
    have dom := (StructureOne.instruction q ld wb n m z d).1
    have path := (modes _ dom).2.1.mpr ⟨dom,field.2.2.2.1⟩
    simpa only [rowStep,(fetchWord_iff ..).mpr img,path] using
      (StructureOne.exact_original ..).mp (StructureOne.all_roots q ld wb) n m z d s t img
  · intro sh ld wb
    apply (StructureMany.exact_original ..).mpr
    intro n m z d s t img
    obtain ⟨_,q,_,op,_,_,_,_⟩ := StructureMany.fields sh ld wb n m z d
    have dom := (StructureMany.instruction sh ld wb n m z d).1
    have path := (modes _ dom).2.2.1.mpr ⟨dom,by rw [q,op]; unfold StructureMany.accepted; rw [StructureMany.chosen]; exact ⟨rfl,rfl⟩⟩
    simpa only [rowStep,(fetchWord_iff ..).mpr img,path] using
      (StructureMany.exact_original ..).mp (StructureMany.all_roots sh ld wb) n m z d s t img
  · intro sh z ld
    apply (Interleaved.exact_original ..).mpr
    intro n m sz d s t img
    obtain ⟨wb,q,_,op,_,_,mr,_⟩ := Interleaved.fields sh z ld n m d
    have dom := (Interleaved.instruction sh z ld n m d).1
    have path := (modes _ dom).2.2.2.mpr ⟨dom,by
      rw [wb,q,op,mr]; unfold Interleaved.accepted; rw [Interleaved.chosen]; exact ⟨rfl,rfl,rfl,by cases sh <;> rfl⟩⟩
    simpa only [rowStep,(fetchWord_iff ..).mpr img,path] using
      (Interleaved.exact_original ..).mp (Interleaved.all_roots sh z ld) n m sz d s t img

def agree [VmMeta Meta] (r : BitVec 32) (a : Arch) (y : CpuState O Meta) : Prop :=
  let n := r.extractLsb' 5 5
  match locate r with
  | .outside => y.status≠.Running
  | .interleaved => Interleaved.condition (Interleaved.shapeAt r) (Interleaved.elementAt r) (r.getLsbD 22) y n
  | .one => if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready a n ∧
      StructureOne.allowed (r.getLsbD 30) (r.getLsbD 22) n y=true else y.status≠.Running
  | .many => if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready a n ∧
      StructureMany.allowed (StructureMany.shapeAt r) (r.getLsbD 22) n y=true else y.status≠.Running

theorem comparison [VmMeta Meta] (R : State → State → Prop) (org : originals R) (p : CpuProgram O Meta)
    (s : State) (y : CpuState O Meta) (rel : Related s y) (h : StructureMemory.domain (fetchWord s.arch)) :
    ((∀ t, R s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, R s t ∧ Related t u)) ↔
      agree (fetchWord s.arch) s.arch y := by
  let r := fetchWord s.arch
  have seg := modes r h
  change _ ↔ agree r s.arch y
  unfold agree
  cases tag : locate r with
  | outside => exact StructureOutside.comparison R org.1 p s y rel h (seg.1.mp tag)
  | one =>
    exact StructureOne.comparison _ _ _ R org.2.1 p s y rel _ _ _ _
      ((fetchWord_iff ..).mp (StructureOne.complete _ (seg.2.1.mp tag)))
  | many =>
    exact StructureMany.comparison _ _ _ R org.2.2.1 p s y rel _ _ _ _
      ((fetchWord_iff ..).mp (StructureMany.complete _ (seg.2.2.1.mp tag)))
  | interleaved =>
    exact Interleaved.comparison _ _ _ R org.2.2.2 p s y rel _ _ _
      ((fetchWord_iff ..).mp (Interleaved.complete _ (seg.2.2.2.mp tag)))

theorem fetched_comparison [VmMeta Meta] (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta)
    (rel : Related s y) (h : StructureMemory.domain (fetchWord s.arch)) :
    ((∀ t, rowStep s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, rowStep s t ∧ Related t u)) ↔
      agree (fetchWord s.arch) s.arch y := comparison rowStep all_roots p s y rel h

/-- The original trace covers the outside path too, including DIT, status and fetch failure. -/
theorem full_trace (p : Program) (s u : Arm64.State) (dom : StructureMemory.domain (fetchWord (dm s))) :
    let r := fetchWord (dm s)
    stepEffects p s u=.pc s.pc :: (if StructureMemory.enabled s then (StructureMemory.actual r).elim [] (instEffects s u) else []) :=
  StructureMemory.fullTrace _ p s u dom ((fetched_bytes ..).mpr ((fetchWord_iff ..).mp rfl))

def successorHistory (r : BitVec 32) (s : State) :=
  let n := r.extractLsb' 5 5
  let m := r.extractLsb' 16 5
  let d := r.extractLsb' 0 5
  let ld := r.getLsbD 22
  let wb := r.getLsbD 23
  match locate r with
  | .outside => s.history
  | .one => (StructureOne.after (r.getLsbD 30) ld wb n m d s).history
  | .many => (StructureMany.after (StructureMany.shapeAt r) ld wb n m d s).history
  | .interleaved => (Interleaved.after (Interleaved.shapeAt r) (Interleaved.elementAt r) ld n m d s).history

theorem native_history (R : State → State → Prop) (org : originals R) (s t : State)
    (dom : StructureMemory.domain (fetchWord s.arch)) (st : R s t) :
    let r := fetchWord s.arch
    locate r≠.outside ∧ (ready s.arch (r.extractLsb' 5 5) → t.history=successorHistory r s) := by
  let r := fetchWord s.arch
  have seg := modes r dom
  change locate r≠.outside ∧ (ready s.arch (r.extractLsb' 5 5) → t.history=successorHistory r s)
  cases tag : locate r with
  | outside => exact False.elim (StructureOutside.stuck R org.1 s t (seg.1.mp tag) st)
  | one =>
    have graph := ((StructureOne.exact_original ..).mp (org.2.1 ..) _ _ _ _ s t
      ((fetchWord_iff ..).mp (StructureOne.complete _ (seg.2.1.mp tag)))).mp st
    exact ⟨by decide,fun h => by simpa only [successorHistory,tag] using congrArg NativeFields.history (graph.2 h).symm⟩
  | many =>
    have graph := ((StructureMany.exact_original ..).mp (org.2.2.1 ..) _ _ _ _ s t
      ((fetchWord_iff ..).mp (StructureMany.complete _ (seg.2.2.1.mp tag)))).mp st
    exact ⟨by decide,fun h => by simpa only [successorHistory,tag] using congrArg NativeFields.history (graph.2 h).symm⟩
  | interleaved =>
    have graph := ((Interleaved.exact_original ..).mp (org.2.2.2 ..) _ _ 0 _ s t
      ((fetchWord_iff ..).mp (Interleaved.complete _ (seg.2.2.2.mp tag)))).mp st
    change Interleaved.graph (Interleaved.shapeAt r) (Interleaved.elementAt r) (r.getLsbD 22) _ _ _ s t at graph
    cases ok : Interleaved.legal (Interleaved.shapeAt r) (Interleaved.elementAt r)
    · simp only [Interleaved.graph,ok,Bool.false_eq_true,↓reduceIte] at graph
    · simp only [Interleaved.graph,ok,↓reduceIte] at graph
      exact ⟨by decide,fun h => by simpa only [successorHistory,tag] using congrArg NativeFields.history (graph.2 h).symm⟩

theorem census : StructureOutside.count (fun wb _ _ _ => !wb)=262144 ∧
    StructureOutside.count (fun wb _ _ _ => wb)=8388608 ∧
    StructureOutside.count (fun _ _ _ _ => true)=8650752 ∧
    6201344+540672+1351680+487424+69632=8650752 := by decide +kernel

#print axioms modes
#print axioms all_roots
#print axioms comparison
#print axioms fetched_comparison
#print axioms full_trace
#print axioms native_history
#print axioms census
end HOLBridge.Physical.StructureRow
