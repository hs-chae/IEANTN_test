import CondAction
import FamilySimulation

namespace HOLBridge.Conditional
open Arm64 HOLBridge.DeepMind HOLBridge.Ports HOLBridge.StatePorts
open HOLBridge.FamilyMemory (bytesAt)

def assemble (s : NativeFields H) (pc : BitVec 64) (f : BitVec 4) : NativeFields H :=
  ⟨{s.arch with pc:=pc, flags:=f},s.history⟩

def graph (wide sub imm : Bool) (n m : BitVec 5) (c z : BitVec 4) (s t : NativeFields H) : Prop :=
  ∃ pc, addGraph s.arch.pc 4 pc ∧ frameGraph (NativeFields H) t.arch.pc pc t
    (assemble s pc (nextFlags s.arch wide sub imm n m c z))

theorem graph_iff (s : CpuState O V) (h : H) (wide sub imm : Bool) (n m : BitVec 5) (c z : BitVec 4)
    (t : NativeFields H) : graph wide sub imm n m c z ⟨dm s,h⟩ t ↔ t=⟨dm (doneState s wide sub imm n m c z),h⟩ := by
  have assembly : assemble ⟨dm s,h⟩ (s.pc+4) (nextFlags (dm s) wide sub imm n m c z)=
      ⟨dm (doneState s wide sub imm n m c z),h⟩ := by
    simp only [assemble,doneState,dm,CpuState.advancePC,CpuState.setPState,flag_roundtrip]
    rfl
  simp only [graph,addGraph_iff,frameGraph_iff]
  constructor
  · rintro ⟨pc,rfl,_,eq⟩
    exact eq.trans assembly
  · rintro rfl
    exact ⟨_,rfl,rfl,assembly.symm⟩

def nativeStep (wide sub imm : Bool) (n m : BitVec 5) (c z : BitVec 4) (s t : NativeFields H) : Prop :=
  s.arch.pc.toNat%4=0 ∧ graph wide sub imm n m c z s t

def Bidirectional [VmMeta V] (p : CpuProgram O V) (s : NativeFields H) (y : CpuState O V)
    (wide sub imm : Bool) (n m : BitVec 5) (c z : BitVec 4) : Prop :=
  (∀ t, nativeStep wide sub imm n m c z s t → ∃ u, Step p y u ∧ Related t u) ∧
  (∀ u, Step p y u → ∃ t, nativeStep wide sub imm n m c z s t ∧ Related t u)

theorem all_outcomes_iff [VmMeta V] (p : CpuProgram O V) (s : NativeFields H) (y : CpuState O V)
    (wide sub imm : Bool) (n m : BitVec 5) (c z : BitVec 4) (rel : Related s y)
    (bytes : bytesAt s.arch (word wide sub imm n m c z)) :
    Bidirectional p s y wide sub imm n m c z ↔
      if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true else y.status≠.Running := by
  obtain ⟨a,h⟩ := s
  change a=dm y at rel
  subst a
  let post : NativeFields H := ⟨dm (doneState y wide sub imm n m c z),h⟩
  by_cases align : y.pc.toNat%4=0
  · rw [ite_eq_left align]
    have nt (t : NativeFields H) : nativeStep wide sub imm n m c z ⟨dm y,h⟩ t ↔ t=post :=
      (and_iff_right align).trans (graph_iff ..)
    constructor
    · intro pair
      obtain ⟨u,st,matched⟩ := pair.1 post ((nt _).mpr rfl)
      obtain ⟨run,out⟩ := (fullStep p y u wide sub imm n m c z bytes).mp st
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
      have dt (u : CpuState O V) : Step p y u ↔ u=doneState y wide sub imm n m c z := by
        have step := fullStep p y u wide sub imm n m c z bytes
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
        fun u st => False.elim (bad (((fullStep p y u wide sub imm n m c z bytes).mp st).1))⟩

theorem events (p : Program) (s u : State) (h : H) (t : NativeFields H) (wide sub imm : Bool)
    (n m : BitVec 5) (c z : BitVec 4) (bytes : bytesAt (dm s) (word wide sub imm n m c z))
    (step : nativeStep wide sub imm n m c z ⟨dm s,h⟩ t) :
    t.history=h ∧ stepEffects p s u=.pc s.pc ::
      (if s.mem.canExec s.pc 4=true ∧ s.dit=false then
        [.nonDit (leak s wide imm n m)] else []) := by
  have hist := (graph_iff ..).mp step.2
  have align : s.pc.toNat%4=0 := step.1
  exact ⟨hist ▸ rfl,by simpa [align] using fullTrace p s u wide sub imm n m c z bytes⟩

#print axioms graph_iff
#print axioms all_outcomes_iff
#print axioms events
end HOLBridge.Conditional
