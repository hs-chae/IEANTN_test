import CondFlags
import BranchSimulation

namespace HOLBridge.TestBranch
open Arm64 HOLBridge.DeepMind HOLBridge.StatePorts
open HOLBridge.FamilyMemory (rejectMask rejectWord)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

inductive Form where
  | flags (f : BitVec 19) (c : BitVec 4)
  | compare (wide nz : Bool) (f : BitVec 19) (r : BitVec 5)
  | bit (hi nz : Bool) (f : BitVec 14) (r b : BitVec 5)

def word : Form → BitVec 32
  | .flags f c => 0x54#8 ++ f ++ 0#1 ++ c
  | .compare wide nz f r => BitVec.ofBool wide ++ 26#6 ++ BitVec.ofBool nz ++ f ++ r
  | .bit hi nz f r b => BitVec.ofBool hi ++ 27#6 ++ BitVec.ofBool nz ++ b ++ f ++ r

def flagsOf (w : BitVec 32) := Form.flags (w.extractLsb' 5 19) (w.extractLsb' 0 4)
def compareOf (w : BitVec 32) := Form.compare (w.getLsbD 31) (w.getLsbD 24) (w.extractLsb' 5 19) (w.extractLsb' 0 5)
def bitOf (w : BitVec 32) := Form.bit (w.getLsbD 31) (w.getLsbD 24) (w.extractLsb' 5 14) (w.extractLsb' 0 5)
  (w.extractLsb' 19 5)

def offset : Form → BitVec 64
  | .flags f _ | .compare _ _ f _ => f.signExtend 64 <<< 2
  | .bit _ _ f _ _ => f.signExtend 64 <<< 2

def action (a : Form) : Instr :=
  match a with
  | .flags _ c => .bCond (CondCode.ofBits c) (offset a)
  | .compare wide nz _ r => .cbz (RegWidth.ofBool wide) nz (Reg.fromZRBits r) (offset a)
  | .bit hi nz _ r b => .tbz (RegWidth.ofBool hi) nz (Reg.fromZRBits r)
      ((if hi then 32 else 0)+b.toNat) (offset a)

theorem flags_decode (w : BitVec 32) (cube : w &&& 0xff000010#32=0x54000000#32) :
    decode w=some (action (flagsOf w)) := by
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
  have g393 := beq_iff_eq.mpr cube
  simp only [decode,g251, g255, g257, g261, g267, g271, g275, g287, g297, g315, g331, g350, g363, g373, g381,g393,Bool.false_eq_true,↓reduceIte]
  rfl

theorem flags_fields (f : BitVec 19) (c : BitVec 4) :
    flagsOf (word (.flags f c))=.flags f c := by
  unfold flagsOf word <;> bv_normalize

theorem flags_fixed (f : BitVec 19) (c : BitVec 4) :
    word (.flags f c) &&& 0xff000010#32=0x54000000#32 := by
  change ((84#8 ++ f ++ 0#1 ++ c) &&& (255#8 ++ 0#19 ++ 1#1 ++ 0#4)) =
    84#8 ++ 0#19 ++ 0#1 ++ 0#4
  simp only [@BitVec.and_append 28 4,@BitVec.and_append 27 1,@BitVec.and_append 8 19,BitVec.and_zero]
  rfl

theorem flags_complete (w : BitVec 32) :
    w &&& 0xff000010#32=0x54000000#32 ↔ w=word (flagsOf w) := by
  constructor
  · intro mask
    let here (k : Fin 32) := (w &&& 0xff000010#32).getLsbD k=(0x54000000#32).getLsbD k →
      w.getLsbD k=(word (flagsOf w)).getLsbD k
    have bits : ∀ k : Fin 32, here k := by
      simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
      repeat' apply And.intro
      all_goals
        dsimp only [here]
        intro h
      all_goals
        simp (config := {decide := true}) only [word,flagsOf,@BitVec.getLsbD_append 28 4,@BitVec.getLsbD_append 27 1,@BitVec.getLsbD_append 8 19,
          BitVec.getLsbD_extractLsb',BitVec.getLsbD_and,Fin.val_zero,Fin.val_succ,
          Nat.reduceAdd,Nat.reduceSub,Bool.true_and,Bool.false_and,decide_true] at h ⊢
      all_goals first | rfl | exact h | (change (_ && true)=_ at h; exact (Bool.and_true _).symm.trans h)
    exact BitVec.eq_of_getLsbD_eq (fun i hi => bits ⟨i,hi⟩ (congrArg (·.getLsbD i) mask))
  · intro h
    exact (congrArg (· &&& 0xff000010#32) h).trans (flags_fixed ..)

theorem compare_decode (w : BitVec 32) (cube : w &&& 0x7e000000#32=0x34000000#32) :
    decode w=some (action (compareOf w)) := by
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
  have g373 := beq_iff_eq.mpr cube
  simp only [decode,g251, g255, g257, g261, g267, g271, g275, g287, g297, g315, g331, g350, g363,g373,Bool.false_eq_true,↓reduceIte]
  rfl

theorem compare_fields (hi nz : Bool) (f : BitVec 19) (r : BitVec 5) :
    compareOf (word (.compare hi nz f r))=.compare hi nz f r := by
  cases hi <;> cases nz <;> unfold compareOf word <;> bv_normalize

theorem compare_fixed (hi nz : Bool) (f : BitVec 19) (r : BitVec 5) :
    word (.compare hi nz f r) &&& 0x7e000000#32=0x34000000#32 := by
  change ((_ ++ f ++ r) &&& (126#8 ++ 0#19 ++ 0#5)) = 52#8 ++ 0#19 ++ 0#5
  simp only [@BitVec.and_append 27 5,@BitVec.and_append 8 19,BitVec.and_zero]
  cases hi <;> cases nz <;> rfl

theorem compare_complete (w : BitVec 32) :
    w &&& 0x7e000000#32=0x34000000#32 ↔ w=word (compareOf w) := by
  constructor
  · intro mask
    let here (k : Fin 32) := (w &&& 0x7e000000#32).getLsbD k=(0x34000000#32).getLsbD k →
      w.getLsbD k=(word (compareOf w)).getLsbD k
    have bits : ∀ k : Fin 32, here k := by
      simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
      repeat' apply And.intro
      all_goals
        dsimp only [here]
        intro h
        cases hi : w.getLsbD 31 <;> cases nz : w.getLsbD 24
      all_goals
        simp (config := {decide := true}) only [word,compareOf,hi,nz,@BitVec.getLsbD_append 27 5,@BitVec.getLsbD_append 8 19,@BitVec.getLsbD_append 7 1,@BitVec.getLsbD_append 1 6,
          BitVec.getLsbD_extractLsb',BitVec.getLsbD_and,Fin.val_zero,Fin.val_succ,
          Nat.reduceAdd,Nat.reduceSub,Bool.true_and,Bool.false_and,decide_true] at h ⊢
      all_goals first | rfl | exact h | exact hi | exact nz | (change (_ && true)=_ at h; exact (Bool.and_true _).symm.trans h)
    exact BitVec.eq_of_getLsbD_eq (fun i hi => bits ⟨i,hi⟩ (congrArg (·.getLsbD i) mask))
  · intro h
    exact (congrArg (· &&& 0x7e000000#32) h).trans (compare_fixed ..)

theorem bit_decode (w : BitVec 32) (cube : w &&& 0x7e000000#32=0x36000000#32) :
    decode w=some (action (bitOf w)) := by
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
  have g381 := beq_iff_eq.mpr cube
  simp only [decode,g251, g255, g257, g261, g267, g271, g275, g287, g297, g315, g331, g350, g363, g373,g381,Bool.false_eq_true,↓reduceIte]
  rfl

theorem bit_fields (hi nz : Bool) (f : BitVec 14) (r b : BitVec 5) :
    bitOf (word (.bit hi nz f r b))=.bit hi nz f r b := by
  cases hi <;> cases nz <;> unfold bitOf word <;> bv_normalize

theorem bit_fixed (hi nz : Bool) (f : BitVec 14) (r b : BitVec 5) :
    word (.bit hi nz f r b) &&& 0x7e000000#32=0x36000000#32 := by
  change ((_ ++ b ++ f ++ r) &&& (126#8 ++ 0#5 ++ 0#14 ++ 0#5)) = 54#8 ++ 0#5 ++ 0#14 ++ 0#5
  simp only [@BitVec.and_append 27 5,@BitVec.and_append 13 14,@BitVec.and_append 8 5,BitVec.and_zero]
  cases hi <;> cases nz <;> rfl

theorem bit_complete (w : BitVec 32) :
    w &&& 0x7e000000#32=0x36000000#32 ↔ w=word (bitOf w) := by
  constructor
  · intro mask
    let here (k : Fin 32) := (w &&& 0x7e000000#32).getLsbD k=(0x36000000#32).getLsbD k →
      w.getLsbD k=(word (bitOf w)).getLsbD k
    have bits : ∀ k : Fin 32, here k := by
      simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
      repeat' apply And.intro
      all_goals
        dsimp only [here]
        intro h
        cases hi : w.getLsbD 31 <;> cases nz : w.getLsbD 24
      all_goals
        simp (config := {decide := true}) only [word,bitOf,hi,nz,@BitVec.getLsbD_append 27 5,@BitVec.getLsbD_append 13 14,@BitVec.getLsbD_append 8 5,@BitVec.getLsbD_append 7 1,@BitVec.getLsbD_append 1 6,
          BitVec.getLsbD_extractLsb',BitVec.getLsbD_and,Fin.val_zero,Fin.val_succ,
          Nat.reduceAdd,Nat.reduceSub,Bool.true_and,Bool.false_and,decide_true] at h ⊢
      all_goals first | rfl | exact h | exact hi | exact nz | (change (_ && true)=_ at h; exact (Bool.and_true _).symm.trans h)
    exact BitVec.eq_of_getLsbD_eq (fun i hi => bits ⟨i,hi⟩ (congrArg (·.getLsbD i) mask))
  · intro h
    exact (congrArg (· &&& 0x7e000000#32) h).trans (bit_fixed ..)

theorem raw_decode (a : Form) : decode (word a)=some (action a) := by
  cases a with
  | flags f c => rw [flags_decode _ (flags_fixed ..),flags_fields]
  | compare hi nz f r => rw [compare_decode _ (compare_fixed ..),compare_fields]
  | bit hi nz f r b => rw [bit_decode _ (bit_fixed ..),bit_fields]

theorem raw_counts : 2^19*2^4=8388608 ∧ 2*2*2^19*32=67108864 ∧ 2*2*2^14*32*32=67108864 := by decide

private theorem cat (a : BitVec j) (b : BitVec k) : (a++b).toNat=a.toNat*2^k+b.toNat := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt b.isLt,Nat.shiftLeft_eq]

theorem numeric (a : Form) : (word a).toNat=match a with
    | .flags f c => 1409286144+32*f.toNat+c.toNat
    | .compare hi nz f r => 872415232+(if hi then 2147483648 else 0)+(if nz then 16777216 else 0)+32*f.toNat+r.toNat
    | .bit hi nz f r b => 905969664+(if hi then 2147483648 else 0)+(if nz then 16777216 else 0)+
        524288*b.toNat+32*f.toNat+r.toNat := by
  cases a with
  | flags f c =>
    simp only [word,@cat 28 4,@cat 27 1,@cat 8 19] <;> simp <;> omega
  | compare hi nz f r =>
    cases hi <;> cases nz <;> simp only [word,@cat 27 5,@cat 8 19,@cat 7 1,@cat 1 6] <;> simp <;> omega
  | bit hi nz f r b =>
    cases hi <;> cases nz <;> simp only [word,@cat 27 5,@cat 13 14,@cat 8 5,@cat 7 1,@cat 1 6] <;> simp <;> omega

theorem offset19 (f : BitVec 19) : ((f.signExtend 64 <<< 2):BitVec 64).toInt=
    if f.toNat<262144 then ((4*f.toNat:Nat):Int) else ((4*f.toNat:Nat):Int)-2097152 := by
  have b:=f.isLt
  rw [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide]
  simp only [BitVec.toNat_shiftLeft,BitVec.toNat_signExtend,BitVec.toNat_setWidth,Nat.shiftLeft_eq,BitVec.msb_eq_decide]
  split <;> split <;> split <;> simp_all <;> omega

theorem offset14 (f : BitVec 14) : ((f.signExtend 64 <<< 2):BitVec 64).toInt=
    if f.toNat<8192 then ((4*f.toNat:Nat):Int) else ((4*f.toNat:Nat):Int)-65536 := by
  have b:=f.isLt
  rw [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide]
  simp only [BitVec.toNat_shiftLeft,BitVec.toNat_signExtend,BitVec.toNat_setWidth,Nat.shiftLeft_eq,BitVec.msb_eq_decide]
  split <;> split <;> split <;> simp_all <;> omega

#print axioms raw_decode
#print axioms flags_complete
#print axioms compare_complete
#print axioms bit_complete
#print axioms numeric
end HOLBridge.TestBranch
