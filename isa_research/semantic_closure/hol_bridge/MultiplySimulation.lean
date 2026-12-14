import MultiplyAction
import FamilySimulation

namespace HOLBridge.Multiply
open Arm64 HOLBridge.DeepMind HOLBridge.Ports HOLBridge.StatePorts
open HOLBridge.FamilyMemory (zr updated bytesAt fetched_bytes)

def assemble (s : NativeFields H) (d : BitVec 5) (pc v : BitVec 64) : NativeFields H :=
  ⟨⟨pc,updated s.arch.regs d v,s.arch.vectors,s.arch.flags,s.arch.bytes⟩,s.history⟩

def valueGraph (k : Kind) (x y old v : BitVec 64) : Prop :=
  let e := expression k x y old
  if width k then integerGraph e v else ∃ w : BitVec 32, integerGraph e w ∧ v=w.zeroExtend 64

theorem value_iff (k : Kind) (x y old v : BitVec 64) : valueGraph k x y old v ↔ v=result k x y old := by
  cases h : width k <;> simp only [valueGraph,result,h,Bool.false_eq_true,↓reduceIte,integerGraph_iff,exists_eq_left]

def graph (k : Kind) (n m d a : BitVec 5) (s t : NativeFields H) : Prop :=
  ∃ pc v, addGraph s.arch.pc 4 pc ∧ valueGraph k (zr s.arch n) (zr s.arch m) (zr s.arch a) v ∧
    frameGraph (NativeFields H) t.arch.pc pc t (assemble s d pc v)

theorem graph_iff (s : CpuState O V) (h : H) (k : Kind) (n m d a : BitVec 5)
    (t : NativeFields H) : graph k n m d a ⟨dm s,h⟩ t ↔ t=⟨dm (doneState s k n m d a),h⟩ := by
  let v := result k (zr (dm s) n) (zr (dm s) m) (zr (dm s) a)
  have assembly : assemble ⟨dm s,h⟩ d (s.pc+4) v=⟨dm (doneState s k n m d a),h⟩ := by
    exact congrArg (fun r => (⟨⟨s.pc+4,r,(dm s).vectors,(dm s).flags,s.mem.read8⟩,h⟩ : NativeFields H))
      (FamilyMemory.update_read s d v).symm
  simp only [graph,addGraph_iff,value_iff,frameGraph_iff]
  constructor
  · rintro ⟨pc,val,rfl,rfl,_,eq⟩
    exact eq.trans assembly
  · rintro rfl
    exact ⟨_,_,rfl,rfl,rfl,assembly.symm⟩

def nativeStep (k : Kind) (n m d a : BitVec 5) (s t : NativeFields H) : Prop :=
  s.arch.pc.toNat%4=0 ∧ graph k n m d a s t

def Bidirectional [VmMeta V] (p : CpuProgram O V) (s : NativeFields H) (y : CpuState O V)
    (k : Kind) (n m d a : BitVec 5) : Prop :=
  (∀ t, nativeStep k n m d a s t → ∃ u, Step p y u ∧ Related t u) ∧
  (∀ u, Step p y u → ∃ t, nativeStep k n m d a s t ∧ Related t u)

theorem all_outcomes_iff [VmMeta V] (p : CpuProgram O V) (s : NativeFields H) (y : CpuState O V)
    (k : Kind) (n m d a : BitVec 5) (rel : Related s y)
    (bytes : bytesAt s.arch (word k n m d a)) :
    Bidirectional p s y k n m d a ↔
      if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true else y.status≠.Running := by
  obtain ⟨arch,h⟩ := s
  change arch=dm y at rel
  subst arch
  let post : NativeFields H := ⟨dm (doneState y k n m d a),h⟩
  by_cases align : y.pc.toNat%4=0
  · rw [ite_eq_left align]
    have nt (t : NativeFields H) : nativeStep k n m d a ⟨dm y,h⟩ t ↔ t=post :=
      (and_iff_right align).trans (graph_iff ..)
    constructor
    · intro pair
      obtain ⟨u,st,matched⟩ := pair.1 post ((nt _).mpr rfl)
      obtain ⟨run,out⟩ := (fullStep p y u k n m d a bytes).mp st
      refine ⟨run,?_⟩
      by_cases deny : y.mem.canExec y.pc 4=true
      · exact deny
      exfalso
      rw [ite_eq_right (fun good => deny good.2)] at out
      subst u
      have pc := congrArg Arch.pc matched
      have adv : y.pc+4#64=y.pc := pc
      have contradiction := (BitVec.add_right_inj y.pc).mp (adv.trans (BitVec.add_zero y.pc).symm)
      exact (by decide : 4#64≠0#64) contradiction
    · rintro ⟨run,exec⟩
      have dt (u : CpuState O V) : Step p y u ↔ u=doneState y k n m d a := by
        have step := fullStep p y u k n m d a bytes
        rw [ite_eq_left ⟨align,exec⟩] at step
        exact step.trans (and_iff_right run)
      constructor
      · intro t st
        obtain rfl := (nt _).mp st
        exact ⟨_,(dt _).mpr rfl,rfl⟩
      · intro u st
        obtain rfl := (dt _).mp st
        exact ⟨post,(nt _).mpr rfl,rfl⟩
  · rw [ite_eq_right align]
    constructor
    · intro pair run
      have st := (noFetchStep p y _ run (.inl align)).mpr rfl
      obtain ⟨t,nt,_⟩ := pair.2 _ st
      exact align nt.1
    · intro bad
      exact ⟨fun _ nt => False.elim (align nt.1),
        fun u st => False.elim (bad (((fullStep p y u k n m d a bytes).mp st).1))⟩

theorem events (p : Program) (s u : State) (h : H) (t : NativeFields H) (k : Kind)
    (n m d a : BitVec 5) (bytes : bytesAt (dm s) (word k n m d a))
    (step : nativeStep k n m d a ⟨dm s,h⟩ t) :
    t.history=h ∧ stepEffects p s u=.pc s.pc ::
      (if s.mem.canExec s.pc 4=true ∧ s.dit=false then
        [.nonDit (leak s k n m a)] else []) := by
  have hist := (graph_iff ..).mp step.2
  have align : s.pc.toNat%4=0 := step.1
  exact ⟨hist ▸ rfl,by simpa [align] using fullTrace p s u k n m d a bytes⟩

#print axioms graph_iff
#print axioms all_outcomes_iff
#print axioms events
end HOLBridge.Multiply
