import FamilyAction

namespace HOLBridge.Multiply
open Arm64 HOLBridge.DeepMind HOLBridge.StatePorts
open HOLBridge.FamilyMemory (rejectMask rejectWord acceptMask bytesAt)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

inductive Kind where
  | acc (wide sub : Bool)
  | high (signed : Bool)
  | long (sub : Bool)

def width : Kind → Bool
  | .acc b _ => b
  | _ => true

def subtract : Kind → Bool
  | .acc _ s | .long s => s
  | .high _ => false

def ra (a : BitVec 5) : Kind → BitVec 5
  | .high _ => 31
  | _ => a

def code : Kind → BitVec 3
  | .acc .. => 0
  | .long _ => 5
  | .high sg => if sg then 2 else 6

def word (k : Kind) (n m d a : BitVec 5) : BitVec 32 :=
  BitVec.ofBool (width k) ++ 27#7 ++ code k ++ m ++ BitVec.ofBool (subtract k) ++ ra a k ++ n ++ d

def op : Kind → DataProc3Op
  | .acc _ sub => if sub then .MSUB else .MADD
  | .high sg => if sg then .SMULH else .UMULH
  | .long sub => if sub then .UMSUBL else .UMADDL

def action (k : Kind) (n m d a : BitVec 5) := Instr.dataProc3 (RegWidth.ofBool (width k)) (op k)
  (Reg.fromZRBits d) (Reg.fromZRBits n) (Reg.fromZRBits m) (Reg.fromZRBits (ra a k))

def extract (w : BitVec 32) : Option Instr :=
  let sf := w.getLsbD 31
  let o := (w.extractLsb' 21 3).toNat
  let sub := w.getLsbD 15
  let gen := Instr.dataProc3 (RegWidth.ofBool sf)
  let d:=Reg.fromZRBits (w.extractLsb' 0 5)
  let n:=Reg.fromZRBits (w.extractLsb' 5 5)
  let m:=Reg.fromZRBits (w.extractLsb' 16 5)
  let a:=w.extractLsb' 10 5
  match sf,o,sub with
  | _,0,false => some (gen .MADD d n m (Reg.fromZRBits a))
  | _,0,true => some (gen .MSUB d n m (Reg.fromZRBits a))
  | true,1,false => some (.dataProc3 .W64 .SMADDL d n m (Reg.fromZRBits a))
  | true,1,true => some (.dataProc3 .W64 .SMSUBL d n m (Reg.fromZRBits a))
  | true,2,false => if a==31 then some (.dataProc3 .W64 .SMULH d n m .xzr) else none
  | true,5,false => some (.dataProc3 .W64 .UMADDL d n m (Reg.fromZRBits a))
  | true,5,true => some (.dataProc3 .W64 .UMSUBL d n m (Reg.fromZRBits a))
  | true,6,false => if a==31 then some (.dataProc3 .W64 .UMULH d n m .xzr) else none
  | _,_,_ => none

theorem decode_row (w : BitVec 32) (cube : w &&& 0x7f000000#32=0x1b000000#32) : decode w=extract w := by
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
  have g507 : ((w &&& 0x7fe0e000#32)==0x1ac04000#32)=false := rejectMask _ _ _ _ _ cube (by decide)
  have g517 : ((w &&& 0x7fe00000#32)==0x1ac00000#32)=false := rejectMask _ _ _ _ _ cube (by decide)
  have g533 := beq_iff_eq.mpr cube
  simp only [decode,g251,g255,g257,g261,g267,g271,g275,g287,g297,g315,g331,g350,g363,g373,g381,g393,g400,g410,g424,g441,g456,g465,g478,g488,g507,g517,g533,Bool.false_eq_true,↓reduceIte]
  rfl

theorem raw_fields (k : Kind) (n m d a : BitVec 5) :
    let w:=word k n m d a
    w.getLsbD 31=width k ∧ w.extractLsb' 21 3=code k ∧ w.getLsbD 15=subtract k ∧ w.extractLsb' 10 5=ra a k ∧
    w.extractLsb' 5 5=n ∧ w.extractLsb' 16 5=m ∧ w.extractLsb' 0 5=d := by
  cases k with
  | acc wide sub => cases wide <;> cases sub <;> simp only [width,word,code,subtract,ra] <;> bv_normalize
  | high sg => cases sg <;> simp only [width,word,code,subtract,ra] <;> bv_normalize
  | long sub => cases sub <;> simp only [width,word,code,subtract,ra] <;> bv_normalize

theorem fixed (k : Kind) (n m d a : BitVec 5) : word k n m d a &&& 0x7f000000#32=0x1b000000#32 := by
  change ((_ ++ 27#7 ++ _ ++ m ++ _ ++ _ ++ n ++ d) &&& (0#1 ++ 127#7 ++ 0#3 ++ 0#5 ++ 0#1 ++ 0#5 ++ 0#5 ++ 0#5)) =
    0#1 ++ 27#7 ++ 0#3 ++ 0#5 ++ 0#1 ++ 0#5 ++ 0#5 ++ 0#5
  simp only [@BitVec.and_append 27 5,@BitVec.and_append 22 5,@BitVec.and_append 17 5,@BitVec.and_append 16 1,
    @BitVec.and_append 11 5,@BitVec.and_append 8 3,@BitVec.and_append 1 7,BitVec.and_zero]
  rfl

theorem raw_decode (k : Kind) (n m d a : BitVec 5) : decode (word k n m d a)=some (action k n m d a) := by
  obtain ⟨sf,oc,sub,av,rn,rm,rd⟩ := raw_fields k n m d a
  rw [decode_row _ (fixed ..)]
  simp only [extract,sf,oc,sub,av,rn,rm,rd]
  clear sf oc sub av rn rm rd
  cases k with
  | acc wide sub => cases wide <;> cases sub <;> rfl
  | high sg => cases sg <;> rfl
  | long sub => cases sub <;> rfl

def operands (k : Kind) (w : BitVec 32) := word k (w.extractLsb' 5 5) (w.extractLsb' 16 5) (w.extractLsb' 0 5) (w.extractLsb' 10 5)

theorem acc_complete (w : BitVec 32) : w &&& 0x7fe00000#32=0x1b000000#32 ↔ w=operands (.acc (w.getLsbD 31) (w.getLsbD 15)) w := by
  have digit (j : Fin 32) : (((w &&& 0x7fe00000#32).getLsbD j)=(0x1b000000#32).getLsbD j) ↔
      (w.getLsbD j=(operands (.acc (w.getLsbD 31) (w.getLsbD 15)) w).getLsbD j) := by
    revert j
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    repeat' apply And.intro
    all_goals cases sf : w.getLsbD 31 <;> cases sub : w.getLsbD 15
    all_goals
      simp (config := {decide := true}) only [operands,word,width,code,subtract,ra,sf,sub,↓reduceIte,Bool.false_eq_true,
        @BitVec.getLsbD_append 27 5,@BitVec.getLsbD_append 22 5,@BitVec.getLsbD_append 17 5,
        @BitVec.getLsbD_append 16 1,@BitVec.getLsbD_append 11 5,@BitVec.getLsbD_append 8 3,
        @BitVec.getLsbD_append 1 7,BitVec.getLsbD_extractLsb',BitVec.getLsbD_and,Fin.val_zero,
        Fin.val_succ,Nat.reduceAdd,Nat.reduceSub,Bool.true_and,Bool.false_and,
        Bool.and_true,Bool.and_false,decide_true,iff_self,eq_self]
    all_goals first | rfl | simp_all
  constructor
  · intro h
    exact BitVec.eq_of_getLsbD_eq (fun i hi => (digit ⟨i,hi⟩).mp (congrArg (·.getLsbD i) h))
  · intro h
    exact BitVec.eq_of_getLsbD_eq (fun i hi => (digit ⟨i,hi⟩).mpr (congrArg (·.getLsbD i) h))

theorem long_complete (w : BitVec 32) : w &&& 0xffe00000#32=0x9ba00000#32 ↔ w=operands (.long (w.getLsbD 15)) w := by
  have digit (j : Fin 32) : (((w &&& 0xffe00000#32).getLsbD j)=(0x9ba00000#32).getLsbD j) ↔
      (w.getLsbD j=(operands (.long (w.getLsbD 15)) w).getLsbD j) := by
    revert j
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    repeat' apply And.intro
    all_goals cases sub : w.getLsbD 15
    all_goals
      simp (config := {decide := true}) only [operands,word,width,code,subtract,ra,sub,↓reduceIte,Bool.false_eq_true,
        @BitVec.getLsbD_append 27 5,@BitVec.getLsbD_append 22 5,@BitVec.getLsbD_append 17 5,
        @BitVec.getLsbD_append 16 1,@BitVec.getLsbD_append 11 5,@BitVec.getLsbD_append 8 3,
        @BitVec.getLsbD_append 1 7,BitVec.getLsbD_extractLsb',BitVec.getLsbD_and,Fin.val_zero,
        Fin.val_succ,Nat.reduceAdd,Nat.reduceSub,Bool.true_and,Bool.false_and,
        Bool.and_true,Bool.and_false,decide_true,iff_self,eq_self]
    all_goals first | rfl | simp_all
  constructor
  · intro h
    exact BitVec.eq_of_getLsbD_eq (fun i hi => (digit ⟨i,hi⟩).mp (congrArg (·.getLsbD i) h))
  · intro h
    exact BitVec.eq_of_getLsbD_eq (fun i hi => (digit ⟨i,hi⟩).mpr (congrArg (·.getLsbD i) h))

theorem unsigned_high_complete (w : BitVec 32) : w &&& 0xffe0fc00#32=0x9bc07c00#32 ↔ w=operands (.high false) w := by
  have digit (j : Fin 32) : (((w &&& 0xffe0fc00#32).getLsbD j)=(0x9bc07c00#32).getLsbD j) ↔
      (w.getLsbD j=(operands (.high false) w).getLsbD j) := by
    revert j
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    repeat' apply And.intro
    all_goals
      simp (config := {decide := true}) only [operands,word,width,code,subtract,ra,↓reduceIte,Bool.false_eq_true,
        @BitVec.getLsbD_append 27 5,@BitVec.getLsbD_append 22 5,@BitVec.getLsbD_append 17 5,
        @BitVec.getLsbD_append 16 1,@BitVec.getLsbD_append 11 5,@BitVec.getLsbD_append 8 3,
        @BitVec.getLsbD_append 1 7,BitVec.getLsbD_extractLsb',BitVec.getLsbD_and,Fin.val_zero,
        Fin.val_succ,Nat.reduceAdd,Nat.reduceSub,Bool.true_and,Bool.false_and,
        Bool.and_true,Bool.and_false,decide_true,iff_self,eq_self]
    all_goals first | rfl | simp_all
  constructor
  · intro h
    exact BitVec.eq_of_getLsbD_eq (fun i hi => (digit ⟨i,hi⟩).mp (congrArg (·.getLsbD i) h))
  · intro h
    exact BitVec.eq_of_getLsbD_eq (fun i hi => (digit ⟨i,hi⟩).mpr (congrArg (·.getLsbD i) h))

theorem signed_high_complete (w : BitVec 32) : w &&& 0xffe0fc00#32=0x9b407c00#32 ↔ w=operands (.high true) w := by
  have digit (j : Fin 32) : (((w &&& 0xffe0fc00#32).getLsbD j)=(0x9b407c00#32).getLsbD j) ↔
      (w.getLsbD j=(operands (.high true) w).getLsbD j) := by
    revert j
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    repeat' apply And.intro
    all_goals
      simp (config := {decide := true}) only [operands,word,width,code,subtract,ra,↓reduceIte,Bool.false_eq_true,
        @BitVec.getLsbD_append 27 5,@BitVec.getLsbD_append 22 5,@BitVec.getLsbD_append 17 5,
        @BitVec.getLsbD_append 16 1,@BitVec.getLsbD_append 11 5,@BitVec.getLsbD_append 8 3,
        @BitVec.getLsbD_append 1 7,BitVec.getLsbD_extractLsb',BitVec.getLsbD_and,Fin.val_zero,
        Fin.val_succ,Nat.reduceAdd,Nat.reduceSub,Bool.true_and,Bool.false_and,
        Bool.and_true,Bool.and_false,decide_true,iff_self,eq_self]
    all_goals first | rfl | simp_all
  constructor
  · intro h
    exact BitVec.eq_of_getLsbD_eq (fun i hi => (digit ⟨i,hi⟩).mp (congrArg (·.getLsbD i) h))
  · intro h
    exact BitVec.eq_of_getLsbD_eq (fun i hi => (digit ⟨i,hi⟩).mpr (congrArg (·.getLsbD i) h))

theorem raw_counts : 2*2*32^4=4194304 ∧ 2*32^4=2097152 ∧ 32^3=32768 := by decide

private theorem cat (x : BitVec j) (y : BitVec k) : (x++y).toNat=x.toNat*2^k+y.toNat := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt y.isLt,Nat.shiftLeft_eq]

theorem numeric (k : Kind) (n m d a : BitVec 5) : (word k n m d a).toNat=
    (match k with
     | .acc hi sub => 0x1b000000+(if hi then 0x80000000 else 0)+(if sub then 0x8000 else 0)+1024*a.toNat
     | .high sg => if sg then 0x9b407c00 else 0x9bc07c00
     | .long sub => 0x9ba00000+(if sub then 0x8000 else 0)+1024*a.toNat)
    +65536*m.toNat+32*n.toNat+d.toNat := by
  simp only [word,@cat 27 5,@cat 22 5,@cat 17 5,@cat 16 1,@cat 11 5,@cat 8 3,@cat 1 7]
  cases k with
  | acc wide sub => cases wide <;> cases sub <;> simp [ra,subtract,width,code] <;> omega
  | long sub => cases sub <;> simp [ra,subtract,width,code] <;> omega
  | high sg => cases sg <;> simp [ra,subtract,width,code] <;> omega

theorem primecover_words :
    word (.high false) 9 8 11 31=0x9bc87d2b#32 ∧
    word (.acc true false) 8 9 11 10=0x9b09290b#32 ∧
    word (.acc true true) 13 12 13 11=0x9b0cadad#32 := by decide

#print axioms raw_decode
#print axioms acc_complete
#print axioms unsigned_high_complete
#print axioms numeric
end HOLBridge.Multiply
