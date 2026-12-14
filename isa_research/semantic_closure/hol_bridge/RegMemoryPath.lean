import RegMemoryDispatch

namespace HOLBridge.Physical.RegMemory
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.FamilyMemory (rowWord bytesAt ready ready_iff fetched_bytes)
open HOLBridge.RegisterOffset (address allowed doneState access baseEvent packed)

/-- Input fields are read anew at each step, even when a preceding store
    changes the byte image or arithmetic wraps at the top of RAM. -/
structure Fields where
  wide : Bool
  load : Bool
  scaled : Bool
  base : BitVec 5
  index : BitVec 5
  dest : BitVec 5

def Fields.word (f : Fields) := rowWord f.wide f.load f.base f.index f.dest (scale f.scaled)
def Fields.addr (f : Fields) (s : Arm64.State) := address f.wide f.scaled (dm s) f.base f.index
def Fields.next (f : Fields) (s : Arm64.State) := doneState f.wide f.load s (f.addr s) f.dest
def Fields.access (f : Fields) (s : Arm64.State) := RegisterOffset.access f.wide f.load (f.addr s)
def Fields.effects (f : Fields) (s : Arm64.State) : List Effect :=
  [.pc s.pc,baseEvent f.wide f.load (f.addr s)] ++
    (if s.dit then [] else [.nonDit [packed f.wide (if f.load then s.mem else (f.next s).mem) (f.addr s)]])

structure Enabled (f : Fields) (s : Arm64.State) : Prop where
  fetch : bytesAt (dm s) f.word
  running : s.status=.Running
  aligned : s.pc.toNat%4=0
  executable : s.mem.canExec s.pc 4=true
  stack : ready (dm s) f.base
  data : allowed f.wide f.load s (f.addr s)=true

def encodeAccess (e : Access) : EventPorts.Payload := EventPorts.fromMem (.inl e)

private theorem source_one (f : Fields) (s : Arm64.State) (ok : Enabled f s) (h : History) (t : State) :
    rowStep ⟨dm s,h⟩ t ↔ t=⟨dm (f.next s),encodeAccess (f.access s)::h⟩ :=
  ((exact_original ..).mp (all_source_roots f.wide f.load f.scaled) f.base f.index f.dest _ t ok.fetch).trans
    ((native_total ..).trans ((and_iff_right ok.aligned).trans (imp_iff_right ok.stack)))

private theorem scale_read (k : Bool) : (scale k).getLsbD 0=k := by cases k <;> rfl

private theorem lean_one (f : Fields) (s : Arm64.State) (ok : Enabled f s) (p : Program) (u : Arm64.State) :
    Step p s u ↔ u=f.next s := by
  have execution := RegisterOffset.fullStep p s u f.wide f.load f.base f.index f.dest (scale f.scaled)
    ((fetched_bytes ..).mpr ok.fetch)
  rw [scale_read,ite_eq_left ⟨ok.aligned,ok.executable⟩,ite_eq_left ((ready_iff ..).mp ok.stack),
    ite_eq_left (show allowed _ _ s (address _ _ (dm s) _ _)=true from ok.data)] at execution
  exact execution.trans (and_iff_right ok.running)

theorem effect_one (f : Fields) (s : Arm64.State) (ok : Enabled f s) (p : Program) :
    stepEffects p s (f.next s)=f.effects s := by
  have trace := RegisterOffset.fullTrace p s (f.next s) f.wide f.load f.base f.index f.dest (scale f.scaled)
    ((fetched_bytes ..).mpr ok.fetch)
  rw [scale_read,ite_eq_left ⟨ok.aligned,ok.executable,(ready_iff ..).mp ok.stack,ok.data⟩] at trace
  exact trace

/-- Admissibility checks physical bytes and permissions at the current original
    Linux machine state at every prefix; it assumes no sequence of transitions. -/
def Admissible : List Fields → Arm64.State → Prop
  | [], _ => True
  | f::fs, s => Enabled f s ∧ Admissible fs (f.next s)

def finalState : List Fields → Arm64.State → Arm64.State
  | [], s => s
  | f::fs, s => finalState fs (f.next s)
def accesses : List Fields → Arm64.State → List Access
  | [], _ => []
  | f::fs, s => f.access s :: accesses fs (f.next s)
def effects : List Fields → Arm64.State → List Effect
  | [], _ => []
  | f::fs, s => f.effects s ++ effects fs (f.next s)

/-- Exactly n transitions in the given relation. -/
def exactSteps (r : α → α → Prop) : Nat → α → α → Prop
  | 0, s, t => t=s
  | n+1, s, t => ∃ u, r s u ∧ exactSteps r n u t

theorem native_path (fs : List Fields) (s : Arm64.State) (ok : Admissible fs s) (h : History) (t : State) :
    exactSteps rowStep fs.length ⟨dm s,h⟩ t ↔
      t=⟨dm (finalState fs s),((accesses fs s).map encodeAccess).reverse ++ h⟩ := by
  induction fs generalizing s h with
  | nil => rfl
  | cons f fs ih =>
    change (∃ u, rowStep ⟨dm s,h⟩ u ∧ exactSteps rowStep fs.length u t) ↔ _
    simp only [source_one f s ok.1 h,exists_eq_left,ih (f.next s) ok.2,
      finalState,accesses,List.map_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]

theorem linux_path (p : Program) (fs : List Fields) (s : Arm64.State) (ok : Admissible fs s) :
    (∀ u, exactSteps (Step p) fs.length s u ↔ u=finalState fs s) ∧
      StepsTrace p s (finalState fs s) (effects fs s) := by
  induction fs generalizing s with
  | nil => exact ⟨fun _ => Iff.rfl,.refl _⟩
  | cons f fs ih =>
    obtain ⟨uniq,trace⟩ := ih (f.next s) ok.2
    refine ⟨fun u => ?_,?_⟩
    · change (∃ v, Step p s v ∧ exactSteps (Step p) fs.length v u) ↔ _
      simpa only [lean_one f s ok.1 p,exists_eq_left,finalState] using uniq u
    · have actual := StepsTrace.step ((lean_one f s ok.1 p _).mpr rfl) trace
      rw [effect_one f s ok.1 p] at actual
      exact actual

theorem access_projection (fs : List Fields) (s : Arm64.State) :
    (effects fs s).filterMap observe=accesses fs s := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    simp only [effects,accesses,List.filterMap_append,ih]
    have head : (f.effects s).filterMap observe=[f.access s] := by
      cases f with
      | mk w b k n m d => cases b <;> cases dflag : s.dit <;> simp [Fields.effects,Fields.access,baseEvent,
          RegisterOffset.access,dflag] <;> rfl
    rw [head]
    rfl

#print axioms native_path
#print axioms linux_path
#print axioms access_projection
end HOLBridge.Physical.RegMemory
