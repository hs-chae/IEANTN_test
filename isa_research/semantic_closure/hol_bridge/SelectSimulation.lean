import SelectAction
import FamilySimulation

namespace HOLBridge.Select
open Arm64 HOLBridge.DeepMind HOLBridge.Ports HOLBridge.StatePorts
open HOLBridge.FamilyMemory (zr updated bytesAt fetched_bytes)

def assemble (s : NativeFields H) (d : BitVec 5) (pc v : BitVec 64) : NativeFields H :=
  ⟨⟨pc,updated s.arch.regs d v,s.arch.vectors,s.arch.flags,s.arch.bytes⟩,s.history⟩

def valueGraph (wide inv inc holds : Bool) (x y v : BitVec 64) : Prop :=
  if wide then numberGraph inv inc holds x y v else ∃ w : BitVec 32,
    numberGraph inv inc holds (x.truncate 32) (y.truncate 32) w ∧ v=w.zeroExtend 64

def graph (wide inv inc : Bool) (n m d : BitVec 5) (c : BitVec 4) (s t : NativeFields H) : Prop :=
  ∃ pc v, addGraph s.arch.pc 4 pc ∧ valueGraph wide inv inc (Conditional.test c s.arch.flags) (zr s.arch n) (zr s.arch m) v ∧
    frameGraph (NativeFields H) t.arch.pc pc t (assemble s d pc v)

def output (wide inv inc holds : Bool) (x y : BitVec 64) :=
  if wide then value inv inc holds x y else (value inv inc holds (x.truncate 32) (y.truncate 32)).zeroExtend 64

theorem value_iff (wide inv inc holds : Bool) (x y v : BitVec 64) :
    valueGraph wide inv inc holds x y v ↔ v=output wide inv inc holds x y := by
  cases wide
  · simp only [valueGraph,output,Bool.false_eq_true,↓reduceIte,numberGraph_iff _ _ _ _ _ _ (by decide : 0<32),exists_eq_left]
  · exact numberGraph_iff _ _ _ _ _ _ (by decide)

theorem graph_iff (s : CpuState O V) (h : H) (wide inv inc : Bool) (n m d : BitVec 5) (c : BitVec 4)
    (t : NativeFields H) : graph wide inv inc n m d c ⟨dm s,h⟩ t ↔ t=⟨dm (doneState s wide inv inc n m d c),h⟩ := by
  let v := output wide inv inc (Conditional.test c (flagBits s.pstate)) (s.readReg64 (Reg.fromZRBits n)) (s.readReg64 (Reg.fromZRBits m))
  have assembly : assemble ⟨dm s,h⟩ d (s.pc+4) v=⟨dm (doneState s wide inv inc n m d c),h⟩ := by
    have eq := congrArg (fun r => (⟨⟨s.pc+4,r,(dm s).vectors,(dm s).flags,s.mem.read8⟩,h⟩ : NativeFields H))
      (FamilyMemory.update_read s d v).symm
    cases wide <;> exact eq
  simp only [graph,addGraph_iff,value_iff,frameGraph_iff,←FamilyMemory.zr_read]
  constructor
  · rintro ⟨pc,val,rfl,rfl,_,eq⟩
    exact eq.trans assembly
  · rintro rfl
    exact ⟨_,_,rfl,rfl,by cases wide <;> rfl,assembly.symm⟩

def nativeStep (wide inv inc : Bool) (n m d : BitVec 5) (c : BitVec 4) (s t : NativeFields H) : Prop :=
  s.arch.pc.toNat%4=0 ∧ graph wide inv inc n m d c s t

def Bidirectional [VmMeta V] (p : CpuProgram O V) (s : NativeFields H) (y : CpuState O V)
    (wide inv inc : Bool) (n m d : BitVec 5) (c : BitVec 4) : Prop :=
  (∀ t, nativeStep wide inv inc n m d c s t → ∃ u, Step p y u ∧ Related t u) ∧
  (∀ u, Step p y u → ∃ t, nativeStep wide inv inc n m d c s t ∧ Related t u)

theorem all_outcomes_iff [VmMeta V] (p : CpuProgram O V) (s : NativeFields H) (y : CpuState O V)
    (wide inv inc : Bool) (n m d : BitVec 5) (c : BitVec 4) (rel : Related s y)
    (bytes : bytesAt s.arch (word wide inv inc n m d c)) :
    Bidirectional p s y wide inv inc n m d c ↔
      if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true else y.status≠.Running := by
  obtain ⟨a,h⟩ := s
  change a=dm y at rel
  subst a
  let post : NativeFields H := ⟨dm (doneState y wide inv inc n m d c),h⟩
  by_cases align : y.pc.toNat%4=0
  · rw [ite_eq_left align]
    have nt (t : NativeFields H) : nativeStep wide inv inc n m d c ⟨dm y,h⟩ t ↔ t=post :=
      (and_iff_right align).trans (graph_iff ..)
    constructor
    · intro pair
      obtain ⟨u,st,matched⟩ := pair.1 post ((nt _).mpr rfl)
      obtain ⟨run,out⟩ := (fullStep p y u wide inv inc n m d c bytes).mp st
      refine ⟨run,?_⟩
      by_cases deny : y.mem.canExec y.pc 4=true
      · exact deny
      exfalso
      rw [ite_eq_right (fun good => deny good.2)] at out
      subst u
      have pc := congrArg Arch.pc matched
      have adv : y.pc+4#64=y.pc := by cases wide <;> exact pc
      have contradiction := (BitVec.add_right_inj y.pc).mp (adv.trans (BitVec.add_zero y.pc).symm)
      exact (by decide : 4#64≠0#64) contradiction
    · rintro ⟨run,exec⟩
      have dt (u : CpuState O V) : Step p y u ↔ u=doneState y wide inv inc n m d c := by
        have step := fullStep p y u wide inv inc n m d c bytes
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
        fun u st => False.elim (bad (((fullStep p y u wide inv inc n m d c bytes).mp st).1))⟩

theorem events (p : Program) (s u : State) (h : H) (t : NativeFields H) (wide inv inc : Bool)
    (n m d : BitVec 5) (c : BitVec 4) (bytes : bytesAt (dm s) (word wide inv inc n m d c))
    (step : nativeStep wide inv inc n m d c ⟨dm s,h⟩ t) :
    t.history=h ∧ stepEffects p s u=.pc s.pc ::
      (if s.mem.canExec s.pc 4=true ∧ s.dit=false then
        [.nonDit (Conditional.leak s wide false n m)] else []) := by
  have hist := (graph_iff ..).mp step.2
  have align : s.pc.toNat%4=0 := step.1
  exact ⟨hist ▸ rfl,by simpa [align] using fullTrace p s u wide inv inc n m d c bytes⟩

#print axioms graph_iff
#print axioms all_outcomes_iff
#print axioms events
end HOLBridge.Select
