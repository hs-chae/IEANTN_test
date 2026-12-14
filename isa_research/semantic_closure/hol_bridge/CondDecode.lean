import CondFlags

namespace HOLBridge.Conditional
open Arm64 HOLBridge.DeepMind HOLBridge.StatePorts
open HOLBridge.FamilyMemory (rejectMask rejectWord acceptMask)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def word (wide sub imm : Bool) (n m : BitVec 5) (c z : BitVec 4) : BitVec 32 :=
  (if wide then (if sub then 0x7d2#11 else 0x5d2#11) else (if sub then 0x3d2#11 else 0x1d2#11)) ++
    m ++ c ++ (if imm then 2#2 else 0#2) ++ n ++ 0#1 ++ z

def action (wide sub imm : Bool) (n m : BitVec 5) (c z : BitVec 4) : Instr :=
  if imm then .condCompareImm (RegWidth.ofBool wide) sub (Reg.fromZRBits n) m z (CondCode.ofBits c)
  else .condCompareReg (RegWidth.ofBool wide) sub (Reg.fromZRBits n) (Reg.fromZRBits m) z (CondCode.ofBits c)

def rawAction (w : BitVec 32) := action (w.getLsbD 31) (w.getLsbD 30) (w.getLsbD 11)
  (w.extractLsb' 5 5) (w.extractLsb' 16 5) (w.extractLsb' 12 4) (w.extractLsb' 0 4)

theorem decode_row (w : BitVec 32) (cube : w &&& 0x3fe00410#32=0x3a400000#32) : decode w=some (rawAction w) := by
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
  have g465 := beq_iff_eq.mpr cube
  simp only [decode,g251, g255, g257, g261, g267, g271, g275, g287, g297, g315, g331, g350, g363, g373, g381, g393, g400, g410, g424, g441, g456,g465,Bool.false_eq_true,↓reduceIte]
  unfold rawAction action
  split <;> rfl

theorem fixed (wide sub imm : Bool) (n m : BitVec 5) (c z : BitVec 4) :
    word wide sub imm n m c z &&& 0x3fe00410#32=0x3a400000#32 := by
  change ((_ ++ m ++ c ++ _ ++ n ++ 0#1 ++ z) &&& (0x1ff#11 ++ 0#5 ++ 0#4 ++ 1#2 ++ 0#5 ++ 1#1 ++ 0#4)) =
    0x1d2#11 ++ 0#5 ++ 0#4 ++ 0#2 ++ 0#5 ++ 0#1 ++ 0#4
  simp only [@BitVec.and_append 28 4,@BitVec.and_append 27 1,@BitVec.and_append 22 5,
    @BitVec.and_append 20 2,@BitVec.and_append 16 4,@BitVec.and_append 11 5,BitVec.and_zero]
  cases wide <;> cases sub <;> cases imm <;> rfl

theorem raw_fields (wide sub imm : Bool) (n m : BitVec 5) (c z : BitVec 4) :
    let w:=word wide sub imm n m c z
    w.getLsbD 31=wide ∧ w.getLsbD 30=sub ∧ w.getLsbD 11=imm ∧ w.extractLsb' 5 5=n ∧
    w.extractLsb' 16 5=m ∧ w.extractLsb' 12 4=c ∧ w.extractLsb' 0 4=z := by
  cases wide <;> cases sub <;> cases imm <;> simp only [word,↓reduceIte,Bool.false_eq_true] <;> bv_normalize

theorem raw_decode (wide sub imm : Bool) (n m : BitVec 5) (c z : BitVec 4) :
    decode (word wide sub imm n m c z)=some (action wide sub imm n m c z) := by
  obtain ⟨wf,sf,im,rn,rm,cc,nz⟩ := raw_fields wide sub imm n m c z
  rw [decode_row _ (fixed ..)]
  simp only [rawAction,wf,sf,im,rn,rm,cc,nz]

def recover (w : BitVec 32) := word (w.getLsbD 31) (w.getLsbD 30) (w.getLsbD 11)
  (w.extractLsb' 5 5) (w.extractLsb' 16 5) (w.extractLsb' 12 4) (w.extractLsb' 0 4)

theorem raw_complete (w : BitVec 32) : w &&& 0x3fe00410#32=0x3a400000#32 ↔ w=recover w := by
  constructor
  · intro mask
    let here (k : Fin 32) := (w &&& 0x3fe00410#32).getLsbD k=(0x3a400000#32).getLsbD k →
      w.getLsbD k=(recover w).getLsbD k
    have bits : ∀ k : Fin 32, here k := by
      simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
      repeat' apply And.intro
      all_goals
        dsimp only [here]
        intro h
        cases wide : w.getLsbD 31 <;> cases sub : w.getLsbD 30 <;> cases imm : w.getLsbD 11
      all_goals
        simp (config := {decide := true}) only [word,recover,wide,sub,imm,↓reduceIte,
          @BitVec.getLsbD_append 28 4,@BitVec.getLsbD_append 27 1,@BitVec.getLsbD_append 22 5,
          @BitVec.getLsbD_append 20 2,@BitVec.getLsbD_append 16 4,@BitVec.getLsbD_append 11 5,
          BitVec.getLsbD_extractLsb',BitVec.getLsbD_and,Fin.val_zero,Fin.val_succ,
          Nat.reduceAdd,Nat.reduceSub,Bool.true_and,Bool.false_and,decide_true] at h ⊢
      all_goals first | rfl | exact h | exact wide | exact sub | exact imm | (change (_ && true)=_ at h; exact (Bool.and_true _).symm.trans h)
    exact BitVec.eq_of_getLsbD_eq (fun i hi => bits ⟨i,hi⟩ (congrArg (·.getLsbD i) mask))
  · intro h
    exact (congrArg (· &&& 0x3fe00410#32) h).trans (fixed ..)

theorem raw_cell (w : BitVec 32) (imm : Bool) :
    (w &&& 0x3fe00410#32=0x3a400000#32 ∧ w.getLsbD 11=imm) ↔
    ∃ wide sub n m c z, w=word wide sub imm n m c z := by
  constructor
  · rintro ⟨mask,rfl⟩
    exact ⟨_,_,_,_,_,_,(raw_complete w).mp mask⟩
  · rintro ⟨wide,sub,n,m,c,z,rfl⟩
    exact ⟨fixed ..,(raw_fields wide sub imm n m c z).2.2.1⟩

theorem raw_count : 2*2*32*32*16*16=1048576 := by decide

private theorem cat (a : BitVec j) (b : BitVec k) : (a++b).toNat=a.toNat*2^k+b.toNat := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt b.isLt,Nat.shiftLeft_eq]

theorem numeric (wide sub imm : Bool) (n m : BitVec 5) (c z : BitVec 4) :
    (word wide sub imm n m c z).toNat=977272832+(if wide then 2147483648 else 0)+
      (if sub then 1073741824 else 0)+(if imm then 2048 else 0)+65536*m.toNat+4096*c.toNat+32*n.toNat+z.toNat := by
  unfold word
  simp only [@cat 28 4,@cat 27 1,@cat 22 5,@cat 20 2,@cat 16 4,@cat 11 5]
  cases wide <;> cases sub <;> cases imm <;> simp <;> omega

#print axioms raw_complete
#print axioms raw_cell
#print axioms numeric
#print axioms raw_decode
end HOLBridge.Conditional
