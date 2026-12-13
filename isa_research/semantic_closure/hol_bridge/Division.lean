import FamilyAction

namespace HOLBridge.Division
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.FamilyMemory (rejectWord rejectMask acceptMask bytesAt fetched_bytes)
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def width (w : BitVec 32) := RegWidth.ofBool (w.getLsbD 31)
def rn (w : BitVec 32) := Reg.fromZRBits (w.extractLsb' 5 5)
def rm (w : BitVec 32) := Reg.fromZRBits (w.extractLsb' 16 5)
def rd (w : BitVec 32) := Reg.fromZRBits (w.extractLsb' 0 5)
def code (w : BitVec 32) := w.extractLsb' 10 6

def operation : Nat → Option DataProc2Op
  | 2 => some .UDIV
  | 3 => some .SDIV
  | 8 => some .LSLV
  | 9 => some .LSRV
  | 10 => some .ASRV
  | 11 => some .RORV
  | _ => none

def make (w : BitVec 32) (op : DataProc2Op) := Instr.dataProc2 (width w) op (rd w) (rn w) (rm w)

def base (w : BitVec 32) : Prop := w &&& 0x7fe00000#32 = 0x1ac00000#32
def outside (w : BitVec 32) : Prop := base w ∧ w &&& 0x7fe0e000#32 ≠ 0x1ac04000#32 ∧
  w &&& 0x7fe0f000#32 ≠ 0x1ac02000#32

theorem decode_row (w : BitVec 32) (cube : w &&& 0x7fe00000#32 = 0x1ac00000#32)
    (notCRC : w &&& 0x7fe0e000#32 ≠ 0x1ac04000#32) :
    decode w=(operation (code w).toNat).map (make w) := by
  have g251 : (w == 0xd503201f#32) = false := rejectWord _ _ _ _ cube (by decide)
  have g255 : ((w &&& 0xffe0001f#32) == 0xd4000001#32) = false := rejectMask _ _ _ _ _ cube (by decide)
  have g257 : ((w &&& 0xffe0001f#32) == 0xd4200000#32) = false := rejectMask _ _ _ _ _ cube (by decide)
  have g261 : ((w &&& 0xfffff01f#32) == 0xd503201f#32) = false := rejectMask _ _ _ _ _ cube (by decide)
  have g267 : ((w &&& 0xffff0000#32) == 0x00000000#32 && w != 0#32) = false := by
    rw [rejectMask _ _ _ _ _ cube (by decide)]
    rfl
  have g271 : ((w &&& 0xffffffe0#32) == 0xd50b7420#32) = false := rejectMask _ _ _ _ _ cube (by decide)
  have g275 : ((w &&& 0x1f000000#32) == 0x10000000#32) = false := rejectMask _ _ _ _ _ cube (by decide)
  have g287 : ((w &&& 0x1f800000#32) == 0x11000000#32) = false := rejectMask _ _ _ _ _ cube (by decide)
  have g297 : ((w &&& 0x1f800000#32) == 0x12000000#32) = false := rejectMask _ _ _ _ _ cube (by decide)
  have g315 : ((w &&& 0x1f800000#32) == 0x12800000#32) = false := rejectMask _ _ _ _ _ cube (by decide)
  have g331 : ((w &&& 0x1f800000#32) == 0x13000000#32) = false := rejectMask _ _ _ _ _ cube (by decide)
  have g350 : ((w &&& 0x7f800000#32) == 0x13800000#32) = false := rejectMask _ _ _ _ _ cube (by decide)
  have g363 : ((w &&& 0x7c000000#32) == 0x14000000#32) = false := rejectMask _ _ _ _ _ cube (by decide)
  have g373 : ((w &&& 0x7e000000#32) == 0x34000000#32) = false := rejectMask _ _ _ _ _ cube (by decide)
  have g381 : ((w &&& 0x7e000000#32) == 0x36000000#32) = false := rejectMask _ _ _ _ _ cube (by decide)
  have g393 : ((w &&& 0xff000010#32) == 0x54000000#32) = false := rejectMask _ _ _ _ _ cube (by decide)
  have g400 : ((w &&& 0xff9ffc1f#32) == 0xd61f0000#32) = false := rejectMask _ _ _ _ _ cube (by decide)
  have g410 : ((w &&& 0x1f000000#32) == 0x0a000000#32) = false := rejectMask _ _ _ _ _ cube (by decide)
  have g424 : ((w &&& 0x1f200000#32) == 0x0b000000#32) = false := rejectMask _ _ _ _ _ cube (by decide)
  have g441 : ((w &&& 0x1fe00000#32) == 0x0b200000#32) = false := rejectMask _ _ _ _ _ cube (by decide)
  have g456 : ((w &&& 0x1fe0fc00#32) == 0x1a000000#32) = false := rejectMask _ _ _ _ _ cube (by decide)
  have g465 : ((w &&& 0x3fe00410#32) == 0x3a400000#32) = false := rejectMask _ _ _ _ _ cube (by decide)
  have g478 : ((w &&& 0x3fe00800#32) == 0x1a800000#32) = false := rejectMask _ _ _ _ _ cube (by decide)
  have g488 : ((w &&& 0x7fff0000#32) == 0x5ac00000#32) = false := rejectMask _ _ _ _ _ cube (by decide)
  have g507 : (w &&& 0x7fe0e000#32 == 0x1ac04000#32)=false :=
    Bool.eq_false_iff.mpr (fun h => notCRC (beq_iff_eq.mp h))
  have g517 := beq_iff_eq.mpr cube
  simp only [decode,g251, g255, g257, g261, g267, g271, g275, g287, g297, g315, g331, g350, g363, g373, g381, g393, g400, g410, g424, g441, g456, g465, g478, g488,g507,g517,Bool.false_eq_true,↓reduceIte]
  unfold make width rd rn rm code operation
  split <;> split <;> first | rfl | contradiction | omega

def word (wide : Bool) (op : BitVec 6) (n m d : BitVec 5) : BitVec 32 :=
  (if wide then 0x4d6#11 else 0xd6#11) ++ m ++ op ++ n ++ d

theorem fixed (wide : Bool) (op : BitVec 6) (n m d : BitVec 5) : base (word wide op n m d) := by
  change ((_ ++ m ++ op ++ n ++ d) &&& (0x3ff#11 ++ 0#5 ++ 0#6 ++ 0#5 ++ 0#5)) =
    0xd6#11 ++ 0#5 ++ 0#6 ++ 0#5 ++ 0#5
  simp only [@BitVec.and_append 27 5,@BitVec.and_append 22 5,@BitVec.and_append 16 6,
    @BitVec.and_append 11 5,BitVec.and_zero]
  cases wide <;> rfl

theorem raw_fields (wide : Bool) (op : BitVec 6) (n m d : BitVec 5) :
    (word wide op n m d).getLsbD 31=wide ∧ code (word wide op n m d)=op ∧
    (word wide op n m d).extractLsb' 5 5=n ∧ (word wide op n m d).extractLsb' 16 5=m ∧
    (word wide op n m d).extractLsb' 0 5=d := by
  cases wide <;> simp only [word,code,↓reduceIte,Bool.false_eq_true] <;> bv_normalize

theorem raw_complete (w : BitVec 32) : base w ↔ w=word (w.getLsbD 31) (code w)
    (w.extractLsb' 5 5) (w.extractLsb' 16 5) (w.extractLsb' 0 5) := by
  constructor
  · intro mask
    let here (k : Fin 32) := (w &&& 0x7fe00000#32).getLsbD k = (0x1ac00000#32).getLsbD k →
      w.getLsbD k = (word (w.getLsbD 31) (code w) (w.extractLsb' 5 5) (w.extractLsb' 16 5)
        (w.extractLsb' 0 5)).getLsbD k
    have bits : ∀ k : Fin 32, here k := by
      simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
      repeat' apply And.intro
      all_goals
        dsimp only [here]
        intro h
        cases wide : w.getLsbD 31
      all_goals
        simp (config := {decide := true}) only [word,code,wide,↓reduceIte,
          @BitVec.getLsbD_append 27 5,@BitVec.getLsbD_append 22 5,@BitVec.getLsbD_append 16 6,
          @BitVec.getLsbD_append 11 5,BitVec.getLsbD_extractLsb',BitVec.getLsbD_and,
          Fin.val_zero,Fin.val_succ,Nat.reduceAdd,Nat.reduceSub,Bool.true_and,Bool.false_and,decide_true] at h ⊢
      all_goals first | rfl | exact h | exact wide | (change (_ && true) = _ at h; exact (Bool.and_true _).symm.trans h)
    exact BitVec.eq_of_getLsbD_eq (fun i hi => bits ⟨i,hi⟩ (congrArg (·.getLsbD i) mask))
  · intro h
    exact (congrArg (· &&& 0x7fe00000#32) h).trans (fixed ..)

def outsideCode (op : BitVec 6) : Prop := op.toNat<8 ∨ (12≤op.toNat ∧ op.toNat<16) ∨ 24≤op.toNat

theorem outside_word (wide : Bool) (op : BitVec 6) (n m d : BitVec 5) :
    outside (word wide op n m d) ↔ outsideCode op := by
  have cube := fixed wide op n m d
  have tags (q t : BitVec 6) : (word wide op n m d &&& (0x3ff#11 ++ 0#5 ++ q ++ 0#5 ++ 0#5) =
      (0xd6#11 ++ 0#5 ++ t ++ 0#5 ++ 0#5)) ↔ op &&& q=t := by
    unfold word
    simp only [@BitVec.and_append 27 5,@BitVec.and_append 22 5,@BitVec.and_append 16 6,
      @BitVec.and_append 11 5,BitVec.and_zero]
    cases wide <;> simp <;> simp only [@cat_iff 27 5,@cat_iff 22 5,@cat_iff 16 6,and_true,true_and]
  have finite : ∀ x : BitVec 6, (x &&& 56#6 ≠ 16#6 ∧ x &&& 60#6 ≠ 8#6) ↔ outsideCode x := by
    unfold outsideCode
    decide +kernel
  unfold outside
  rw [and_iff_right cube]
  exact (and_congr (not_congr (tags 56 16)) (not_congr (tags 60 8))).trans (finite op)

theorem outside_fields (w : BitVec 32) : outside w ↔ base w ∧ outsideCode (code w) := by
  by_cases h : base w
  · rw [and_iff_right h]
    have eq := (raw_complete w).mp h
    conv => lhs; rw [eq]
    exact outside_word ..
  · exact ⟨fun z => False.elim (h z.1),fun z => False.elim (h z.1)⟩

def divOp (c : BitVec 6) : Option Bool := if c=2#6 then some false else if c=3#6 then some true else none
def division (w : BitVec 32) (signed : Bool) : Instr := make w (if signed then .SDIV else .UDIV)

theorem decode_outside (w : BitVec 32) (domain : outside w) :
    decode w=(divOp (code w)).map (division w) := by
  have ops : ∀ c : BitVec 6, outsideCode c →
      operation c.toNat = (divOp c).map (fun b => if b then .SDIV else .UDIV) := by
    unfold outsideCode operation divOp
    decide +kernel
  rw [decode_row w domain.1 domain.2.1,ops (code w) ((outside_fields w).mp domain).2]
  cases v : divOp (code w) <;> rfl

def quotient (w : Width) (signed : Bool) (x y : BitVec 64) : BitVec 64 :=
  match w with
  | .W64 => if y=0 then 0 else if signed then x.sdiv y else x/y
  | .W32 =>
    let a := x.truncate 32
    let b := y.truncate 32
    (if b=0 then 0 else if signed then a.sdiv b else a/b).zeroExtend 64

def result (s : CpuState O V) (w : BitVec 32) (signed : Bool) :=
  (s.writeReg (width w) (rd w) (quotient (width w) signed
    (s.readReg (width w) (rn w)) (s.readReg (width w) (rm w)))).advancePC

theorem execution [VmMeta V] (s : CpuState O V) (w : BitVec 32) (signed : Bool) :
    execInstPure (division w signed) s=result s w signed := by
  unfold division make result
  cases signed <;> cases h : width w <;>
    simp [execInstPure,execDataProc2,quotient,beq_iff_eq]

theorem unsigned64_nat (x y : BitVec 64) : (quotient .W64 false x y).toNat=x.toNat/y.toNat := by
  change (if y=0#64 then 0#64 else x/y).toNat=x.toNat/y.toNat
  split
  · next h => subst y; simp
  · simp

def outcome (s : CpuState O V) (w : BitVec 32) :=
  if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true then
    match divOp (code w) with
    | some signed => result s w signed
    | none => {s with status:=.Halted}
  else {s with status:=.Halted}

private theorem noDecode [VmMeta V] (p : CpuProgram O V) (s t : CpuState O V)
    (run : s.status=.Running) (fetch : p.fetchMem s.mem s.pc=none) :
    Step p s t ↔ t={s with status:=.Halted} := by
  constructor
  · intro st
    cases st with
    | exec _ h _ => rw [fetch] at h; contradiction
    | exec_svc _ h _ => rw [fetch] at h; contradiction
    | halt_unmapped => rfl
  · rintro rfl
    exact .halt_unmapped run fetch

theorem fullStep [VmMeta V] (p : CpuProgram O V) (s t : CpuState O V)
    (w : BitVec 32) (domain : outside w) (bytes : bytesAt (dm s) w) :
    Step p s t ↔ s.status=.Running ∧ t=outcome s w := by
  by_cases run : s.status=.Running
  · simp only [run,true_and,outcome]
    by_cases good : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true
    · rw [ite_eq_left good]
      have fetch : p.fetchMem s.mem s.pc=(divOp (code w)).map (division w) := by
        simp [CpuProgram.fetchMem,good.1,good.2,(fetched_bytes ..).mpr bytes,decode_outside w domain]
      cases sign : divOp (code w) with
      | none =>
        rw [sign] at fetch
        exact noDecode p s t run fetch
      | some b =>
        rw [sign] at fetch
        exact (step_of_fetch p s t (division w b) run fetch (by cases b <;> simp [division,make])).trans
          (congrArg (t=·) (execution s w b)).to_iff
    · rw [ite_eq_right good]
      apply noFetchStep p s t run
      by_cases a : s.pc.toNat%4=0
      · exact Or.inr (Bool.eq_false_iff.mpr fun h => good ⟨a,h⟩)
      · exact Or.inl a
  · simp only [run,false_and,iff_false]
    intro st
    cases st <;> contradiction

theorem inst_trace (s t : State) (w : BitVec 32) (signed : Bool) :
    instEffects s t (division w signed) =
      [.divOp (width w) signed (s.readReg (width w) (rn w)) (s.readReg (width w) (rm w))] := by
  cases signed <;> cases hd : s.dit <;>
    simp [division,make,instEffects,instEffectsBase,nonDitDataVals,isDitCovered,hd]

theorem fullTrace (p : Program) (s t : State) (w : BitVec 32) (domain : outside w) (bytes : bytesAt (dm s) w) :
    stepEffects p s t = .pc s.pc ::
      (if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true then
        match divOp (code w) with
        | some signed => [.divOp (width w) signed (s.readReg (width w) (rn w)) (s.readReg (width w) (rm w))]
        | none => []
       else []) := by
  by_cases align : s.pc.toNat%4=0
  · cases h : s.mem.canExec s.pc 4 <;> cases op : divOp (code w) <;>
      simp [stepEffects,CpuProgram.fetchMem,align,h,(fetched_bytes ..).mpr bytes,decode_outside w domain,op,inst_trace]
  · simp [stepEffects,CpuProgram.fetchMem,align]

/-- The original SB fetched relation is empty on the whole physical domain.
    Its two successor coverage directions agree with DM exactly off Running. -/
theorem empty_agreement_iff [VmMeta V] (p : CpuProgram O V) (s : CpuState O V) (w : BitVec 32)
    (domain : outside w) (bytes : bytesAt (dm s) w) :
    (∀ t, ¬Step p s t) ↔ s.status≠.Running := by
  constructor
  · intro empty run
    exact empty (outcome s w) ((fullStep p s _ w domain bytes).mpr ⟨run,rfl⟩)
  · intro bad t st
    exact bad (((fullStep p s t w domain bytes).mp st).1)

theorem unique_running [VmMeta V] (p : CpuProgram O V) (s : CpuState O V) (w : BitVec 32)
    (domain : outside w) (bytes : bytesAt (dm s) w) (run : s.status=.Running) :
    Step p s (outcome s w) ∧ ∀ t, Step p s t → t=outcome s w :=
  ⟨(fullStep p s _ w domain bytes).mpr ⟨run,rfl⟩, fun _ st => ((fullStep p s _ w domain bytes).mp st).2⟩

theorem representatives [VmMeta V] (a : Arch) (seed : CpuState O V) (v : V) (w : BitVec 32)
    (bytes : bytesAt a w) (run : seed.status=.Running) (align : a.pc.toNat%4=0) :
    ∃ y : CpuState O V, dm y=a ∧ y.status=.Running ∧ y.pc.toNat%4=0 ∧
      y.mem.canExec y.pc 4=true ∧ y.mem.read32 y.pc=w := by
  let attrs (_ : BitVec 64) : Option (Perm × V) := some (Perm.rx,v)
  have form := (dm_onto a seed attrs).1
  exact ⟨realize a seed attrs,form,run,align,rfl,(fetched_bytes ..).mpr (form ▸ bytes)⟩

theorem raw_counts :
    ((List.range 64).filter (fun n => n<8 || (12≤n && n<16) || 24≤n)).length=52 ∧
    ((List.range 64).filter (fun n => (n<8 || (12≤n && n<16) || 24≤n) && !(n==2 || n==3))).length=50 ∧
    52*2*(2^5)^3=3407872 ∧ 2*2*(2^5)^3=131072 ∧ 50*2*(2^5)^3=3276800 := by decide +kernel

theorem primecover_words :
    decode 0x9ac2096b#32=some (.dataProc2 .W64 .UDIV (.gpr 11) (.gpr 11) (.gpr 2)) ∧
    decode 0x9acc096d#32=some (.dataProc2 .W64 .UDIV (.gpr 13) (.gpr 11) (.gpr 12)) := by
  rw [decode_outside 0x9ac2096b#32 (by unfold outside base; decide),decode_outside 0x9acc096d#32 (by unfold outside base; decide)]
  decide +kernel

#print axioms primecover_words
#print axioms fullStep
#print axioms fullTrace
#print axioms unsigned64_nat
#print axioms empty_agreement_iff
#print axioms unique_running
#print axioms raw_complete
#print axioms outside_fields
#print axioms decode_outside
end HOLBridge.Division
