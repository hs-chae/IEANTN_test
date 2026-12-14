import CondFlags

namespace HOLBridge.Select
open Arm64 HOLBridge.DeepMind HOLBridge.StatePorts
open HOLBridge.FamilyMemory (rejectMask rejectWord acceptMask)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def word (wide inv inc : Bool) (n m d : BitVec 5) (c : BitVec 4) : BitVec 32 :=
  (if wide then (if inv then 0x6d4#11 else 0x4d4#11) else (if inv then 0x2d4#11 else 0xd4#11)) ++
    m ++ c ++ (if inc then 1#2 else 0#2) ++ n ++ d

def action (wide inv inc : Bool) (n m d : BitVec 5) (c : BitVec 4) : Instr :=
  .condSelect (RegWidth.ofBool wide) (CondSelectOp.ofBits inv inc) (Reg.fromZRBits d)
    (Reg.fromZRBits n) (Reg.fromZRBits m) (CondCode.ofBits c)

def rawAction (w : BitVec 32) := action (w.getLsbD 31) (w.getLsbD 30) (w.getLsbD 10)
  (w.extractLsb' 5 5) (w.extractLsb' 16 5) (w.extractLsb' 0 5) (w.extractLsb' 12 4)

theorem decode_row (w : BitVec 32) (cube : w &&& 0x3fe00800#32=0x1a800000#32) : decode w=some (rawAction w) := by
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
  have g478 := beq_iff_eq.mpr cube
  simp only [decode,g251, g255, g257, g261, g267, g271, g275, g287, g297, g315, g331, g350, g363, g373, g381, g393, g400, g410, g424, g441, g456,g465,g478,Bool.false_eq_true,↓reduceIte]
  rfl

theorem fixed (wide inv inc : Bool) (n m d : BitVec 5) (c : BitVec 4) :
    word wide inv inc n m d c &&& 0x3fe00800#32=0x1a800000#32 := by
  change ((_ ++ m ++ c ++ _ ++ n ++ d) &&& (0x1ff#11 ++ 0#5 ++ 0#4 ++ 2#2 ++ 0#5 ++ 0#5)) =
    0xd4#11 ++ 0#5 ++ 0#4 ++ 0#2 ++ 0#5 ++ 0#5
  simp only [@BitVec.and_append 27 5,@BitVec.and_append 22 5,
    @BitVec.and_append 20 2,@BitVec.and_append 16 4,@BitVec.and_append 11 5,BitVec.and_zero]
  cases wide <;> cases inv <;> cases inc <;> rfl

theorem raw_fields (wide inv inc : Bool) (n m d : BitVec 5) (c : BitVec 4) :
    let w:=word wide inv inc n m d c
    w.getLsbD 31=wide ∧ w.getLsbD 30=inv ∧ w.getLsbD 10=inc ∧ w.extractLsb' 5 5=n ∧
    w.extractLsb' 16 5=m ∧ w.extractLsb' 0 5=d ∧ w.extractLsb' 12 4=c := by
  cases wide <;> cases inv <;> cases inc <;> simp only [word,↓reduceIte,Bool.false_eq_true] <;> bv_normalize

theorem raw_decode (wide inv inc : Bool) (n m d : BitVec 5) (c : BitVec 4) :
    decode (word wide inv inc n m d c)=some (action wide inv inc n m d c) := by
  obtain ⟨wf,sf,im,rn,rm,cc,nz⟩ := raw_fields wide inv inc n m d c
  rw [decode_row _ (fixed ..)]
  simp only [rawAction,wf,sf,im,rn,rm,cc,nz]

def recover (w : BitVec 32) := word (w.getLsbD 31) (w.getLsbD 30) (w.getLsbD 10)
  (w.extractLsb' 5 5) (w.extractLsb' 16 5) (w.extractLsb' 0 5) (w.extractLsb' 12 4)

theorem raw_complete (w : BitVec 32) : w &&& 0x3fe00800#32=0x1a800000#32 ↔ w=recover w := by
  constructor
  · intro mask
    let here (k : Fin 32) := (w &&& 0x3fe00800#32).getLsbD k=(0x1a800000#32).getLsbD k →
      w.getLsbD k=(recover w).getLsbD k
    have bits : ∀ k : Fin 32, here k := by
      simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
      repeat' apply And.intro
      all_goals
        dsimp only [here]
        intro h
        cases wide : w.getLsbD 31 <;> cases inv : w.getLsbD 30 <;> cases inc : w.getLsbD 10
      all_goals
        simp (config := {decide := true}) only [word,recover,wide,inv,inc,↓reduceIte,
          @BitVec.getLsbD_append 27 5,@BitVec.getLsbD_append 22 5,
          @BitVec.getLsbD_append 20 2,@BitVec.getLsbD_append 16 4,@BitVec.getLsbD_append 11 5,
          BitVec.getLsbD_extractLsb',BitVec.getLsbD_and,Fin.val_zero,Fin.val_succ,
          Nat.reduceAdd,Nat.reduceSub,Bool.true_and,Bool.false_and,decide_true] at h ⊢
      all_goals first | rfl | exact h | exact wide | exact inv | exact inc | (change (_ && true)=_ at h; exact (Bool.and_true _).symm.trans h)
    exact BitVec.eq_of_getLsbD_eq (fun i hi => bits ⟨i,hi⟩ (congrArg (·.getLsbD i) mask))
  · intro h
    exact (congrArg (· &&& 0x3fe00800#32) h).trans (fixed ..)

theorem raw_count : 2*2*2*32*32*32*16=4194304 := by decide

private theorem cat (a : BitVec j) (b : BitVec k) : (a++b).toNat=a.toNat*2^k+b.toNat := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt b.isLt,Nat.shiftLeft_eq]

theorem numeric (wide inv inc : Bool) (n m d : BitVec 5) (c : BitVec 4) :
    (word wide inv inc n m d c).toNat=444596224+(if wide then 2147483648 else 0)+
      (if inv then 1073741824 else 0)+(if inc then 1024 else 0)+65536*m.toNat+4096*c.toNat+32*n.toNat+d.toNat := by
  unfold word
  simp only [@cat 27 5,@cat 22 5,@cat 20 2,@cat 16 4,@cat 11 5]
  cases wide <;> cases inv <;> cases inc <;> simp <;> omega

#print axioms raw_complete
#print axioms numeric
#print axioms raw_decode
end HOLBridge.Select
