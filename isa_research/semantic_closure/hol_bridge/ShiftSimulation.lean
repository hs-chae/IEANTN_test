import ShiftAction
import FamilySimulation

namespace HOLBridge.VariableShift
open Arm64 HOLBridge.DeepMind HOLBridge.Ports HOLBridge.StatePorts
open HOLBridge.FamilyMemory (zr updated bytesAt fetched_bytes)

def assemble (s : NativeFields H) (d : BitVec 5) (pc v : BitVec 64) : NativeFields H :=
  ⟨⟨pc,updated s.arch.regs d v,s.arch.vectors,s.arch.flags,s.arch.bytes⟩,s.history⟩

def valueGraph (wide : Bool) (k : BitVec 2) (x y v : BitVec 64) : Prop :=
  if wide then bitGraph (kind k) x y v else ∃ w : BitVec 32,
    bitGraph (kind k) (x.truncate 32) (y.truncate 32) w ∧ v=w.zeroExtend 64

def graph (wide : Bool) (k : BitVec 2) (n m d : BitVec 5) (s t : NativeFields H) : Prop :=
  ∃ pc v, addGraph s.arch.pc 4 pc ∧ valueGraph wide k (zr s.arch n) (zr s.arch m) v ∧
    frameGraph (NativeFields H) t.arch.pc pc t (assemble s d pc v)

def output (wide : Bool) (k : BitVec 2) (x y : BitVec 64) :=
  if wide then shifted (kind k) x y else (shifted (kind k) (x.truncate 32) (y.truncate 32)).zeroExtend 64

theorem value_iff (wide : Bool) (k : BitVec 2) (x y v : BitVec 64) :
    valueGraph wide k x y v ↔ v=output wide k x y := by
  cases wide
  · simp only [valueGraph,output,Bool.false_eq_true,↓reduceIte,bitGraph_iff _ _ _ _ (by decide : 0<32),exists_eq_left]
  · exact bitGraph_iff _ _ _ _ (by decide)

theorem graph_iff (s : CpuState O V) (h : H) (wide : Bool) (k : BitVec 2) (n m d : BitVec 5)
    (t : NativeFields H) : graph wide k n m d ⟨dm s,h⟩ t ↔ t=⟨dm (doneState s wide k n m d),h⟩ := by
  let v := output wide k (s.readReg64 (Reg.fromZRBits n)) (s.readReg64 (Reg.fromZRBits m))
  have assembly : assemble ⟨dm s,h⟩ d (s.pc+4) v=⟨dm (doneState s wide k n m d),h⟩ := by
    have eq := congrArg (fun r => (⟨⟨s.pc+4,r,(dm s).vectors,(dm s).flags,s.mem.read8⟩,h⟩ : NativeFields H))
      (FamilyMemory.update_read s d v).symm
    cases wide <;> exact eq
  simp only [graph,addGraph_iff,value_iff,frameGraph_iff,←FamilyMemory.zr_read]
  constructor
  · rintro ⟨pc,val,rfl,rfl,_,eq⟩
    exact eq.trans assembly
  · rintro rfl
    exact ⟨_,_,rfl,rfl,by cases wide <;> rfl,assembly.symm⟩

def nativeStep (wide : Bool) (k : BitVec 2) (n m d : BitVec 5) (s t : NativeFields H) : Prop :=
  s.arch.pc.toNat%4=0 ∧ graph wide k n m d s t

def Bidirectional [VmMeta V] (p : CpuProgram O V) (s : NativeFields H) (y : CpuState O V)
    (wide : Bool) (k : BitVec 2) (n m d : BitVec 5) : Prop :=
  (∀ t, nativeStep wide k n m d s t → ∃ u, Step p y u ∧ Related t u) ∧
  (∀ u, Step p y u → ∃ t, nativeStep wide k n m d s t ∧ Related t u)

theorem all_outcomes_iff [VmMeta V] (p : CpuProgram O V) (s : NativeFields H) (y : CpuState O V)
    (wide : Bool) (k : BitVec 2) (n m d : BitVec 5) (rel : Related s y)
    (bytes : bytesAt s.arch (word wide k n m d)) :
    Bidirectional p s y wide k n m d ↔
      if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true else y.status≠.Running := by
  obtain ⟨a,h⟩ := s
  change a=dm y at rel
  subst a
  let post : NativeFields H := ⟨dm (doneState y wide k n m d),h⟩
  by_cases align : y.pc.toNat%4=0
  · rw [ite_eq_left align]
    have nt (t : NativeFields H) : nativeStep wide k n m d ⟨dm y,h⟩ t ↔ t=post :=
      (and_iff_right align).trans (graph_iff ..)
    constructor
    · intro pair
      obtain ⟨u,st,matched⟩ := pair.1 post ((nt _).mpr rfl)
      obtain ⟨run,out⟩ := (fullStep p y u wide k n m d bytes).mp st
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
      have dt (u : CpuState O V) : Step p y u ↔ u=doneState y wide k n m d := by
        have step := fullStep p y u wide k n m d bytes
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
        fun u st => False.elim (bad (((fullStep p y u wide k n m d bytes).mp st).1))⟩

theorem events (p : Program) (s u : State) (h : H) (t : NativeFields H) (wide : Bool)
    (k : BitVec 2) (n m d : BitVec 5) (bytes : bytesAt (dm s) (word wide k n m d))
    (step : nativeStep wide k n m d ⟨dm s,h⟩ t) :
    t.history=h ∧ stepEffects p s u=.pc s.pc ::
      (if s.mem.canExec s.pc 4=true ∧ s.dit=false then
        [.nonDit [s.readReg (RegWidth.ofBool wide) (Reg.fromZRBits n),s.readReg (RegWidth.ofBool wide) (Reg.fromZRBits m)]] else []) := by
  have hist := (graph_iff ..).mp step.2
  have align : s.pc.toNat%4=0 := step.1
  exact ⟨hist ▸ rfl,by simpa [align] using fullTrace p s u wide k n m d bytes⟩

private theorem append_val (x : BitVec j) (y : BitVec z) :
    (x++y).toNat=x.toNat*2^z+y.toNat := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt y.isLt,Nat.shiftLeft_eq]

theorem word_numeric (wide : Bool) (k : BitVec 2) (n m d : BitVec 5) :
    (word wide k n m d).toNat=(if wide then 2596282368 else 448798720)+65536*m.toNat+
      1024*k.toNat+32*n.toNat+d.toNat := by
  unfold word Division.word code
  simp only [@append_val 27 5,@append_val 22 5,@append_val 16 6,@append_val 11 5,@append_val 4 2]
  cases wide <;> simp <;> omega

theorem raw_count : 2*4*(2^5)^3=262144 := by decide

#print axioms graph_iff
#print axioms all_outcomes_iff
#print axioms events
#print axioms word_numeric
end HOLBridge.VariableShift
