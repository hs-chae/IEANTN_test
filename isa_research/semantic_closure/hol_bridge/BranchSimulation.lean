import FamilySimulation

namespace HOLBridge.DirectBranch
open Arm64 HOLBridge.DeepMind HOLBridge.Ports HOLBridge.StatePorts
open HOLBridge.FamilyMemory (bytesAt fetched_bytes updated)

structure Jump where
  source : BitVec 64
  destination : BitVec 64
  taken : Bool

abbrev History H := List (Sum Jump H)

def types (H : Type) : String → Type
  | "A" => BitVec 64
  | "B" => BitVec 64 → BitVec 8
  | _ => NativeFields (History H)

def assembled (s : NativeFields (History H)) (link : Bool) (a p v : BitVec 64)
    (m : BitVec 64 → BitVec 8) : NativeFields (History H) :=
  ⟨⟨a,(if link then updated s.arch.regs 30 p else s.arch.regs),s.arch.vectors,s.arch.flags,m⟩,
    .inl ⟨v,a,true⟩::s.history⟩

def graph (link : Bool) (imm : BitVec 26) (s t : NativeFields (History H)) : Prop :=
  ∃ a p v m, move.eval (Env.nil (φ := types H)) (addGraph s.arch.pc (branchOffset imm))
    (addGraph s.arch.pc 4) (fun _ v m => v=s.arch.pc ∧ m=s.arch.bytes)
    (assembled s link) t a p v m

def doneState (s : CpuState O V) (link : Bool) (imm : BitVec 26) :=
  (if link then s.writeReg64 Reg.lr (s.pc+4) else s).setPC (s.pc+branchOffset imm)

theorem graph_iff (s : CpuState O V) (h : History H) (link : Bool) (imm : BitVec 26)
    (t : NativeFields (History H)) :
    graph link imm ⟨dm s,h⟩ t ↔
      t=⟨dm (doneState s link imm),.inl ⟨s.pc,s.pc+branchOffset imm,true⟩::h⟩ := by
  have wires : graph link imm ⟨dm s,h⟩ t ↔
      ∃ a p v m, addGraph s.pc (branchOffset imm) a ∧ addGraph s.pc 4 p ∧
        (v=s.pc ∧ m=s.mem.read8) ∧ t=assembled ⟨dm s,h⟩ link a p v m :=
    exists_congr fun a => exists_congr fun p => exists_congr fun v => exists_congr fun m =>
      Logic.move_iff (types H) (addGraph s.pc (branchOffset imm)) (addGraph s.pc 4)
        (fun _ v m => v=s.pc ∧ m=s.mem.read8) (assembled ⟨dm s,h⟩ link) t a p v m
  rw [wires]
  simp only [addGraph_iff,exists_and_left,exists_eq_left]
  have normalized : assembled ⟨dm s,h⟩ link (s.pc+branchOffset imm) (s.pc+4) s.pc s.mem.read8 =
      ⟨dm (doneState s link imm),.inl ⟨s.pc,s.pc+branchOffset imm,true⟩::h⟩ := by
    cases link
    · rfl
    · exact congrArg (fun r => (⟨⟨s.pc+branchOffset imm,r,(dm s).vectors,(dm s).flags,s.mem.read8⟩,
          .inl ⟨s.pc,s.pc+branchOffset imm,true⟩::h⟩ : NativeFields (History H)))
        (FamilyMemory.update_read s 30 (s.pc+4)).symm
  constructor
  · rintro ⟨v,m,⟨rfl,rfl⟩,rfl⟩
    exact normalized
  · rintro rfl
    exact ⟨_,_,⟨rfl,rfl⟩,normalized.symm⟩

def nativeStep (link : Bool) (imm : BitVec 26) (s t : NativeFields (History H)) : Prop :=
  s.arch.pc.toNat%4=0 ∧ graph link imm s t

theorem fullStep [VmMeta V] (p : CpuProgram O V) (s t : CpuState O V) (link : Bool) (imm : BitVec 26)
    (bytes : bytesAt (dm s) (branchWord link imm)) :
    Step p s t ↔ s.status=.Running ∧
      t=if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true then doneState s link imm else {s with status:=.Halted} := by
  by_cases run : s.status=.Running
  · simp only [run,true_and]
    by_cases good : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true
    · rw [ite_eq_left good]
      exact branchStep p s t link imm run good.1 good.2 ((fetched_bytes ..).mpr bytes)
    · rw [ite_eq_right good]
      apply noFetchStep p s t run
      by_cases a : s.pc.toNat%4=0
      · exact Or.inr (Bool.eq_false_iff.mpr fun h => good ⟨a,h⟩)
      · exact Or.inl a
  · simp only [run,false_and,iff_false]
    intro st
    cases st <;> contradiction

theorem fullTrace (p : Program) (s t : State) (link : Bool) (imm : BitVec 26)
    (bytes : bytesAt (dm s) (branchWord link imm)) :
    stepEffects p s t = [.pc s.pc] := by
  by_cases good : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true
  · exact branchTrace p s t link imm good.1 good.2 ((fetched_bytes ..).mpr bytes)
  · by_cases a : s.pc.toNat%4=0
    · have deny := Bool.eq_false_iff.mpr (fun h => good ⟨a,h⟩)
      simp [stepEffects,CpuProgram.fetchMem,a,deny]
    · simp [stepEffects,CpuProgram.fetchMem,a]

def Bidirectional [VmMeta V] (p : CpuProgram O V) (s : NativeFields (History H)) (y : CpuState O V)
    (link : Bool) (imm : BitVec 26) : Prop :=
  (∀ t, nativeStep link imm s t → ∃ u, Step p y u ∧ Related t u) ∧
  (∀ u, Step p y u → ∃ t, nativeStep link imm s t ∧ Related t u)

theorem outcomes [VmMeta V] (p : CpuProgram O V) (s : NativeFields (History H)) (y : CpuState O V)
    (link : Bool) (imm : BitVec 26) (rel : Related s y) (bytes : bytesAt s.arch (branchWord link imm))
    (run : y.status=.Running) (align : y.pc.toNat%4=0) (exec : y.mem.canExec y.pc 4=true) :
    Bidirectional p s y link imm := by
  obtain ⟨a,h⟩ := s
  change a=dm y at rel
  subst a
  have dt (u : CpuState O V) : Step p y u ↔ u=doneState y link imm :=
    branchStep p y u link imm run align exec ((fetched_bytes ..).mpr bytes)
  constructor
  · intro t ht
    obtain rfl := (graph_iff ..).mp ht.2
    exact ⟨_,(dt _).mpr rfl,rfl⟩
  · intro u hu
    obtain rfl := (dt _).mp hu
    exact ⟨_,⟨align,(graph_iff ..).mpr rfl⟩,rfl⟩

theorem events (p : Program) (y u : State) (h : History H) (t : NativeFields (History H))
    (link : Bool) (imm : BitVec 26) (bytes : bytesAt (dm y) (branchWord link imm))
    (native : nativeStep link imm ⟨dm y,h⟩ t) :
    t.history=.inl ⟨y.pc,y.pc+branchOffset imm,true⟩::h ∧ stepEffects p y u=[.pc y.pc] :=
  ⟨((graph_iff ..).mp native.2) ▸ rfl, fullTrace p y u link imm bytes⟩

theorem representatives [VmMeta V] (a : Arch) (h : History H) (seed : CpuState O V) (v : V)
    (link : Bool) (imm : BitVec 26) (bytes : bytesAt a (branchWord link imm))
    (align : a.pc.toNat%4=0) (run : seed.status=.Running) :
    ∃ y : CpuState O V, Related (⟨a,h⟩ : NativeFields (History H)) y ∧
      y.status=.Running ∧ y.pc.toNat%4=0 ∧ y.mem.canExec y.pc 4=true ∧ y.mem.read32 y.pc=branchWord link imm := by
  let attrs (_ : BitVec 64) : Option (Perm × V) := some (Perm.rx,v)
  let y := realize a seed attrs
  have form := (dm_onto a seed attrs).1
  exact ⟨y,form.symm,run,align,rfl,(fetched_bytes ..).mpr (form ▸ bytes)⟩

theorem zero_offset (imm : BitVec 26) : branchOffset imm = 0 ↔ imm=0 := by
  constructor
  · intro eq
    have val := congrArg BitVec.toNat eq
    rw [branchOffset_nat] at val
    change (if imm.toNat < 33554432 then 4*imm.toNat else 18446744073441116160+4*imm.toNat)=0 at val
    apply BitVec.eq_of_toNat_eq
    change imm.toNat=0
    split at val <;> omega
  · rintro rfl
    rfl

private theorem sameLR (s : CpuState O V) (v : BitVec 64) (keep : s.regs.read 30=v) :
    s.writeReg64 Reg.lr v = s := by
  have eq : s.regs.write 30 v = s.regs := by
    cases q : s.regs with
    | mk r =>
      have h : r 30=v := by simpa [q,RegFile.read] using keep
      unfold RegFile.write
      congr 1
      funext i
      by_cases hit : i=30#5
      · simpa [hit] using h.symm
      · simp [hit]
  cases s
  simp_all [CpuState.writeReg64]

theorem unchanged_iff (s : CpuState O V) (link : Bool) (imm : BitVec 26) :
    dm (doneState s link imm)=dm s ↔ imm=0 ∧ (link=true → s.regs.read 30=s.pc+4) := by
  constructor
  · intro eq
    have pc := congrArg Arch.pc eq
    change s.pc+branchOffset imm=s.pc at pc
    have off := (BitVec.add_right_inj s.pc).mp (pc.trans (BitVec.add_zero s.pc).symm)
    refine ⟨(zero_offset imm).mp off,?_⟩
    rintro rfl
    exact (congrArg (fun a : Arch => a.regs 30) eq).symm
  · rintro ⟨rfl,keep⟩
    cases link
    · simp [doneState,branchOffset,CpuState.setPC]
    · rw [doneState,ite_eq_left rfl,sameLR s _ (keep rfl)]
      simp [branchOffset,CpuState.setPC]

/-- Exact architectural comparison on every matched image. On an execute-denied
    self-loop the unchanged PC and, for BL, unchanged LR permit agreement with
    the halted DM projection. The original recorded events still differ. -/
theorem all_outcomes_iff [VmMeta V] (p : CpuProgram O V) (s : NativeFields (History H)) (y : CpuState O V)
    (link : Bool) (imm : BitVec 26) (rel : Related s y) (bytes : bytesAt s.arch (branchWord link imm)) :
    Bidirectional p s y link imm ↔
      if y.pc.toNat%4=0 then y.status=.Running ∧ (y.mem.canExec y.pc 4=true ∨
        imm=0 ∧ (link=true → y.regs.read 30=y.pc+4)) else y.status≠.Running := by
  obtain ⟨a,h⟩ := s
  change a=dm y at rel
  subst a
  let post : NativeFields (History H) :=
    ⟨dm (doneState y link imm),.inl ⟨y.pc,y.pc+branchOffset imm,true⟩::h⟩
  by_cases align : y.pc.toNat%4=0
  · rw [ite_eq_left align]
    have nt (t : NativeFields (History H)) : nativeStep link imm ⟨dm y,h⟩ t ↔ t=post :=
      (and_iff_right align).trans (graph_iff ..)
    constructor
    · intro pair
      obtain ⟨u,st,matched⟩ := pair.1 post ((nt _).mpr rfl)
      obtain ⟨run,out⟩ := (fullStep p y u link imm bytes).mp st
      refine ⟨run,?_⟩
      by_cases exec : y.mem.canExec y.pc 4=true
      · exact Or.inl exec
      · rw [ite_eq_right (fun good => exec good.2)] at out
        subst u
        exact Or.inr ((unchanged_iff ..).mp matched)
    · rintro ⟨run,exec|keep⟩
      · exact outcomes p _ y link imm rfl bytes run align exec
      · by_cases exec : y.mem.canExec y.pc 4=true
        · exact outcomes p _ y link imm rfl bytes run align exec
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
        fun u st => False.elim (bad (((fullStep p y u link imm bytes).mp st).1))⟩

theorem fixed (link : Bool) (imm : BitVec 26) :
    branchWord link imm &&& 0x7c000000#32 = 0x14000000#32 := by
  change ((_ ++ imm) &&& (0b011111#6 ++ 0#26)) = (0b000101#6 ++ 0#26)
  rw [BitVec.and_append,BitVec.and_zero]
  cases link <;> rfl

theorem raw_complete (w : BitVec 32) : w &&& 0x7c000000#32 = 0x14000000#32 ↔
    w=branchWord (w.getLsbD 31) (w.extractLsb' 0 26) := by
  constructor
  · intro mask
    have small : w.extractLsb' 26 6 &&& 31#6 = 5#6 := by
      have h := congrArg (fun v : BitVec 32 => v.extractLsb' 26 6) mask
      change (w &&& 0x7c000000#32).extractLsb' 26 6 = (0x14000000#32).extractLsb' 26 6 at h
      rw [BitVec.extractLsb'_and,show (0x7c000000#32).extractLsb' 26 6 = 31#6 by decide,
        show (0x14000000#32).extractLsb' 26 6 = 5#6 by decide] at h
      exact h
    have exhaust : ∀ x : BitVec 6, x &&& 31#6 = 5#6 → x = (if x.getLsbD 5 then 37#6 else 5#6) := by
      decide +kernel
    have hi : (w.extractLsb' 26 6).getLsbD 5 = w.getLsbD 31 := by simp
    have known := exhaust _ small
    rw [hi] at known
    unfold branchWord
    rw [← known]
    exact (@BitVec.extractLsb'_append_extractLsb' 6 26 w).symm
  · intro eq
    exact (congrArg (· &&& 0x7c000000#32) eq).trans (fixed ..)

theorem raw_fields (link : Bool) (imm : BitVec 26) :
    (branchWord link imm).getLsbD 31=link ∧ (branchWord link imm).extractLsb' 0 26=imm := by
  cases link <;> unfold branchWord <;> bv_normalize

theorem raw_count : 2*2^26=134217728 := by decide

#print axioms raw_complete
#print axioms all_outcomes_iff
#print axioms unchanged_iff
#print axioms graph_iff
#print axioms outcomes
#print axioms events
#print axioms representatives
end HOLBridge.DirectBranch
