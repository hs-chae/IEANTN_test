import TestBranchAction

namespace HOLBridge.TestBranch
open Arm64 HOLBridge.DeepMind HOLBridge.Ports HOLBridge.StatePorts
open HOLBridge.FamilyMemory (bytesAt)
open HOLBridge.DirectBranch (History)

def assemble (s : NativeFields (History H)) (pc : BitVec 64) (take : Bool) : NativeFields (History H) :=
  ⟨{s.arch with pc:=pc},.inl ⟨s.arch.pc,pc,take⟩::s.history⟩

def graph (a : Form) (s t : NativeFields (History H)) : Prop :=
  let take := taken a s.arch
  ∃ dst next, addGraph s.arch.pc (offset a) dst ∧ addGraph s.arch.pc 4 next ∧
    frameGraph (NativeFields (History H)) t.arch.pc (if take then dst else next) t
      (assemble s (if take then dst else next) take)

theorem graph_iff (s : CpuState O V) (h : History H) (a : Form) (t : NativeFields (History H)) :
    graph a ⟨dm s,h⟩ t ↔ t=⟨dm (doneState s a),.inl ⟨s.pc,target a (dm s),taken a (dm s)⟩::h⟩ := by
  simp only [graph,addGraph_iff,frameGraph_iff]
  constructor
  · rintro ⟨dst,next,rfl,rfl,_,eq⟩
    exact eq
  · rintro rfl
    exact ⟨_,_,rfl,rfl,rfl,rfl⟩

def nativeStep (a : Form) (s t : NativeFields (History H)) := s.arch.pc.toNat%4=0 ∧ graph a s t

def Bidirectional [VmMeta V] (p : CpuProgram O V) (s : NativeFields (History H)) (y : CpuState O V)
    (a : Form) : Prop :=
  (∀ t, nativeStep a s t → ∃ u, Step p y u ∧ Related t u) ∧
  (∀ u, Step p y u → ∃ t, nativeStep a s t ∧ Related t u)

theorem outcomes [VmMeta V] (p : CpuProgram O V) (s : NativeFields (History H)) (y : CpuState O V)
    (a : Form) (rel : Related s y) (bytes : bytesAt s.arch (word a))
    (run : y.status=.Running) (align : y.pc.toNat%4=0) (exec : y.mem.canExec y.pc 4=true) :
    Bidirectional p s y a := by
  obtain ⟨arch,h⟩ := s
  change arch=dm y at rel
  subst arch
  have dt (u : CpuState O V) : Step p y u ↔ u=doneState y a :=
    by
      have st := fullStep p y u a bytes
      rw [ite_eq_left ⟨align,exec⟩] at st
      exact st.trans (and_iff_right run)
  constructor
  · intro t ht
    obtain rfl := (graph_iff ..).mp ht.2
    exact ⟨_,(dt _).mpr rfl,rfl⟩
  · intro u hu
    obtain rfl := (dt _).mp hu
    exact ⟨_,⟨align,(graph_iff ..).mpr rfl⟩,rfl⟩

theorem events (p : Program) (s u : State) (h : History H) (t : NativeFields (History H))
    (a : Form) (bytes : bytesAt (dm s) (word a)) (step : nativeStep a ⟨dm s,h⟩ t) :
    t.history=.inl ⟨s.pc,target a (dm s),taken a (dm s)⟩::h ∧
    stepEffects p s u=.pc s.pc :: (if s.mem.canExec s.pc 4=true ∧ s.dit=false then [.nonDit (leak s a)] else []) := by
  have align : s.pc.toNat%4=0 := step.1
  exact ⟨((graph_iff ..).mp step.2) ▸ rfl,by simpa [align] using fullTrace p s u a bytes⟩

def zero : Form → Prop
  | .flags f _ | .compare _ _ f _ => f=0
  | .bit _ _ f _ _ => f=0

theorem zero_iff (a : Form) : offset a=0 ↔ zero a := by
  cases a with
  | flags f c | compare _ _ f _ =>
    constructor
    · intro eq
      have n := congrArg BitVec.toInt eq
      rw [offset,offset19] at n
      have b:=f.isLt
      apply BitVec.eq_of_toNat_eq
      change (if f.toNat<262144 then ((4*f.toNat:Nat):Int) else ((4*f.toNat:Nat):Int)-2097152)=0 at n
      change f.toNat=0
      split at n <;> omega
    · rintro rfl
      rfl
  | bit _ _ f _ _ =>
    constructor
    · intro eq
      have n := congrArg BitVec.toInt eq
      rw [offset,offset14] at n
      have b:=f.isLt
      apply BitVec.eq_of_toNat_eq
      change (if f.toNat<8192 then ((4*f.toNat:Nat):Int) else ((4*f.toNat:Nat):Int)-65536)=0 at n
      change f.toNat=0
      split at n <;> omega
    · rintro rfl
      rfl

theorem unchanged_iff (s : CpuState O V) (a : Form) :
    dm (doneState s a)=dm s ↔ taken a (dm s)=true ∧ zero a := by
  constructor
  · intro h
    have pc := congrArg Arch.pc h
    change (if taken a (dm s) then s.pc+offset a else s.pc+4)=s.pc at pc
    split at pc
    · rename_i yes
      exact ⟨yes,(zero_iff a).mp ((BitVec.add_right_inj s.pc).mp (pc.trans (BitVec.add_zero _).symm))⟩
    · exact False.elim ((by decide : 4#64≠0#64) ((BitVec.add_right_inj s.pc).mp (pc.trans (BitVec.add_zero _).symm)))
  · rintro ⟨yes,z⟩
    have off := (zero_iff a).mpr z
    simp only [doneState,target,yes,↓reduceIte,off]
    change dm (s.setPC (s.pc+0#64))=dm s
    rw [BitVec.add_zero]
    rfl

theorem all_outcomes_iff [VmMeta V] (p : CpuProgram O V) (s : NativeFields (History H)) (y : CpuState O V)
    (a : Form) (rel : Related s y) (bytes : bytesAt s.arch (word a)) :
    Bidirectional p s y a ↔
      if y.pc.toNat%4=0 then y.status=.Running ∧ (y.mem.canExec y.pc 4=true ∨
        taken a (dm y)=true ∧ zero a) else y.status≠.Running := by
  obtain ⟨arch,h⟩ := s
  change arch=dm y at rel
  subst arch
  let post : NativeFields (History H) :=
    ⟨dm (doneState y a),.inl ⟨y.pc,target a (dm y),taken a (dm y)⟩::h⟩
  by_cases align : y.pc.toNat%4=0
  · rw [ite_eq_left align]
    have nt (t : NativeFields (History H)) : nativeStep a ⟨dm y,h⟩ t ↔ t=post :=
      (and_iff_right align).trans (graph_iff ..)
    constructor
    · intro pair
      obtain ⟨u,st,matched⟩ := pair.1 post ((nt _).mpr rfl)
      obtain ⟨run,out⟩ := (fullStep p y u a bytes).mp st
      refine ⟨run,?_⟩
      by_cases exec : y.mem.canExec y.pc 4=true
      · exact Or.inl exec
      · rw [ite_eq_right (fun good => exec good.2)] at out
        subst u
        exact Or.inr ((unchanged_iff ..).mp matched)
    · rintro ⟨run,exec|keep⟩
      · exact outcomes p _ y a rfl bytes run align exec
      · by_cases exec : y.mem.canExec y.pc 4=true
        · exact outcomes p _ y a rfl bytes run align exec
        · have stable : Related post ({y with status:=.Halted} : CpuState O V) := (unchanged_iff ..).mpr keep
          have dt (u : CpuState O V) : Step p y u ↔ u={y with status:=.Halted} :=
            noFetchStep p y u run (.inr (Bool.eq_false_iff.mpr exec))
          constructor
          · intro t yes
            obtain rfl := (nt _).mp yes
            exact ⟨_,(dt _).mpr rfl,stable⟩
          · intro u yes
            obtain rfl := (dt _).mp yes
            exact ⟨post,(nt _).mpr rfl,stable⟩
  · rw [ite_eq_right align]
    constructor
    · intro pair run
      have st := (noFetchStep p y _ run (.inl align)).mpr rfl
      obtain ⟨t,nt,_⟩ := pair.2 _ st
      exact align nt.1
    · intro bad
      exact ⟨fun _ nt => False.elim (align nt.1),
        fun u st => False.elim (bad (((fullStep p y u a bytes).mp st).1))⟩

#print axioms graph_iff
#print axioms all_outcomes_iff
#print axioms events
end HOLBridge.TestBranch
