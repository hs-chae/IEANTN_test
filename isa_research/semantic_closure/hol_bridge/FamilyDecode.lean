import FetchedMemory
import Std.Tactic.BVDecide

namespace HOLBridge.FamilyMemory
open Arm64 HOLBridge.DeepMind
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def word (load : Bool) (n m t : BitVec 5) (k : BitVec 1) : BitVec 32 :=
  (if load then 0b11111000011#11 else 0b11111000001#11) ++ m ++ 0b011#3 ++ k ++ 0b10#2 ++ n ++ t

def action (b : Bool) (n m t : BitVec 5) (k : Bool) : Instr :=
  let mode := AddrMode.RegOffset (Reg.fromSPBits n) (Reg.fromZRBits m) .UXTX (if k then 3 else 0)
  if b then .ldr .W64 .X64 false (Reg.fromZRBits t) mode else .str .X64 (Reg.fromZRBits t) mode

theorem fixed (b : Bool) (n m t : BitVec 5) (s : BitVec 1) :
    word b n m t s &&& 0xffa0ec00#32 = 0xf8206800#32 := by
  unfold word
  change ((_ ++ m ++ 3#3 ++ s ++ 2#2 ++ n ++ t) &&&
    (0x7fd#11 ++ 0#5 ++ 7#3 ++ 0#1 ++ 3#2 ++ 0#5 ++ 0#5)) =
    0x7c1#11 ++ 0#5 ++ 3#3 ++ 0#1 ++ 2#2 ++ 0#5 ++ 0#5
  simp only [@BitVec.and_append 27 5,@BitVec.and_append 22 5,@BitVec.and_append 20 2, @BitVec.and_append 19 1,@BitVec.and_append 16 3,@BitVec.and_append 11 5,BitVec.and_zero]
  cases b <;> decide +kernel

theorem rejectMask (w cube value mask tag : BitVec 32)
    (known : w &&& cube = value) (bad : value &&& mask ≠ tag &&& cube) :
    (w &&& mask == tag) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have eq := beq_iff_eq.mp h
  apply bad
  rw [←known,←eq]
  ac_rfl
theorem acceptMask (w cube value mask tag : BitVec 32)
    (known : w &&& cube = value) (sub : cube &&& mask = mask) (matchTag : value &&& mask = tag) :
    (w &&& mask == tag) = true := by
  apply beq_iff_eq.mpr
  rw [←matchTag,←known,BitVec.and_assoc,sub]

theorem rejectWord (w cube value tag : BitVec 32) (known : w &&& cube = value)
    (bad : tag &&& cube ≠ value) : (w == tag) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact bad ((beq_iff_eq.mp h) ▸ known)

theorem decode_all (b : Bool) (n m t : BitVec 5) (s : BitVec 1) :
    decode (word b n m t s) = some (action b n m t (s.getLsbD 0)) := by
  have g251 : ((word b n m t s) == 0xd503201f#32) = false := rejectWord _ _ _ _ (fixed b n m t s) (by decide)
  have g255 : (((word b n m t s) &&& 0xffe0001f#32) == 0xd4000001#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g257 : (((word b n m t s) &&& 0xffe0001f#32) == 0xd4200000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g261 : (((word b n m t s) &&& 0xfffff01f#32) == 0xd503201f#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g267 : (((word b n m t s) &&& 0xffff0000#32) == 0x00000000#32 && (word b n m t s) != 0#32) = false := by
    rw [rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)]
    rfl
  have g271 : (((word b n m t s) &&& 0xffffffe0#32) == 0xd50b7420#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g275 : (((word b n m t s) &&& 0x1f000000#32) == 0x10000000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g287 : (((word b n m t s) &&& 0x1f800000#32) == 0x11000000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g297 : (((word b n m t s) &&& 0x1f800000#32) == 0x12000000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g315 : (((word b n m t s) &&& 0x1f800000#32) == 0x12800000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g331 : (((word b n m t s) &&& 0x1f800000#32) == 0x13000000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g350 : (((word b n m t s) &&& 0x7f800000#32) == 0x13800000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g363 : (((word b n m t s) &&& 0x7c000000#32) == 0x14000000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g373 : (((word b n m t s) &&& 0x7e000000#32) == 0x34000000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g381 : (((word b n m t s) &&& 0x7e000000#32) == 0x36000000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g393 : (((word b n m t s) &&& 0xff000010#32) == 0x54000000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g400 : (((word b n m t s) &&& 0xff9ffc1f#32) == 0xd61f0000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g410 : (((word b n m t s) &&& 0x1f000000#32) == 0x0a000000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g424 : (((word b n m t s) &&& 0x1f200000#32) == 0x0b000000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g441 : (((word b n m t s) &&& 0x1fe00000#32) == 0x0b200000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g456 : (((word b n m t s) &&& 0x1fe0fc00#32) == 0x1a000000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g465 : (((word b n m t s) &&& 0x3fe00410#32) == 0x3a400000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g478 : (((word b n m t s) &&& 0x3fe00800#32) == 0x1a800000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g488 : (((word b n m t s) &&& 0x7fff0000#32) == 0x5ac00000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g507 : (((word b n m t s) &&& 0x7fe0e000#32) == 0x1ac04000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g517 : (((word b n m t s) &&& 0x7fe00000#32) == 0x1ac00000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g533 : (((word b n m t s) &&& 0x7f000000#32) == 0x1b000000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g554 : (((word b n m t s) &&& 0x7f800000#32) == 0x28000000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g573 : (((word b n m t s) &&& 0x3e000000#32) == 0x28000000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g613 : (((word b n m t s) &&& 0xffc00000#32) == 0xf9800000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g621 : (((word b n m t s) &&& 0xffe00c00#32) == 0xf8800000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g625 : (((word b n m t s) &&& 0xffe00c00#32) == 0xf8a00800#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g638 : (((word b n m t s) &&& 0x3f200c00#32) == 0x38200000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g658 : (((word b n m t s) &&& 0x3f200c00#32) == 0x19000000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g668 : (((word b n m t s) &&& 0x3f000000#32) == 0x39000000#32) = false := rejectMask _ _ _ _ _ (fixed b n m t s) (by decide)
  have g679 : (((word b n m t s) &&& 0x3f000000#32) == 0x38000000#32) = true := acceptMask _ _ _ _ _ (fixed b n m t s) (by decide) (by decide)
  have f36 : (word b n m t s).extractLsb' 30 2 = 3#2 := by unfold word; bv_normalize
  have f37 : (word b n m t s).extractLsb' 22 2 = (if b then 1#2 else 0#2) := by unfold word; bv_normalize
  have f38 : (word b n m t s).extractLsb' 5 5 = n := by unfold word; bv_normalize
  have f39 : (word b n m t s).extractLsb' 0 5 = t := by unfold word; bv_normalize
  have f40 : (word b n m t s).getLsbD 21 = true := by unfold word; bv_normalize
  have f41 : (word b n m t s).extractLsb' 10 2 = 2#2 := by unfold word; bv_normalize
  have f42 : (word b n m t s).extractLsb' 16 5 = m := by unfold word; bv_normalize
  have f43 : (word b n m t s).extractLsb' 13 3 = 3#3 := by unfold word; bv_normalize
  have f44 : (word b n m t s).getLsbD 12 = s.getLsbD 0 := by unfold word; bv_normalize
  simp only [decode, g251, g255, g257, g261, g267, g271, g275, g287, g297, g315, g331, g350, g363, g373, g381, g393, g400, g410, g424, g441, g456, g465, g478, g488, g507, g517, g533, g554, g573, g613, g621, g625, g638, g658, g668, g679, f36, f37, f38, f39, f40, f41, f42, f43, f44, Bool.false_eq_true, ↓reduceIte]
  cases b <;> rfl

private theorem cat_num (a : BitVec m) (b : BitVec n) :
    (a ++ b).toNat = a.toNat * 2^n + b.toNat := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt b.isLt,Nat.shiftLeft_eq]

theorem word_numeric (b : Bool) (n m t : BitVec 5) (s : BitVec 1) :
    (word b n m t s).toNat = 4162873344 + (if b then 4194304 else 0) + 65536*m.toNat +
        4096*s.toNat + 32*n.toNat + t.toNat := by
  unfold word
  simp only [@cat_num 27 5,@cat_num 22 5,@cat_num 20 2,@cat_num 19 1,@cat_num 16 3,@cat_num 11 5]
  cases b <;> simp <;> omega

theorem complete (w : BitVec 32) : w &&& 0xffa0ec00#32 = 0xf8206800#32 ↔
    w = word (w.getLsbD 22) (w.extractLsb' 5 5) (w.extractLsb' 16 5)
      (w.extractLsb' 0 5) (w.extractLsb' 12 1) := by
  constructor
  · intro mask
    let here (k : Fin 32) := (w &&& 0xffa0ec00#32).getLsbD k = (0xf8206800#32).getLsbD k →
      w.getLsbD k = (word (w.getLsbD 22) (w.extractLsb' 5 5) (w.extractLsb' 16 5)
        (w.extractLsb' 0 5) (w.extractLsb' 12 1)).getLsbD k
    have bits : ∀ k : Fin 32, here k := by
      simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
      repeat' apply And.intro
      all_goals
        dsimp only [here]
        intro h
        cases op : w.getLsbD 22
      all_goals
        simp (config := {decide := true}) only [word,op,↓reduceIte,
          @BitVec.getLsbD_append 27 5,@BitVec.getLsbD_append 22 5,@BitVec.getLsbD_append 20 2,
          @BitVec.getLsbD_append 19 1,@BitVec.getLsbD_append 16 3,@BitVec.getLsbD_append 11 5,
          BitVec.getLsbD_extractLsb',BitVec.getLsbD_and, Fin.val_zero,Fin.val_succ,
          Nat.reduceAdd,Nat.reduceSub,Bool.true_and,Bool.false_and,decide_true] at h ⊢
      all_goals first | rfl | exact h | exact op | (change (_ && true) = _ at h; exact (Bool.and_true _).symm.trans h)
    exact BitVec.eq_of_getLsbD_eq (fun i hi => bits ⟨i,hi⟩ (congrArg (·.getLsbD i) mask))
  · intro h
    exact (congrArg (· &&& 0xffa0ec00#32) h).trans (fixed ..)

theorem word_fields (b : Bool) (n m t : BitVec 5) (k : BitVec 1) :
    (word b n m t k).getLsbD 22 = b ∧ (word b n m t k).extractLsb' 5 5 = n ∧
    (word b n m t k).extractLsb' 16 5 = m ∧ (word b n m t k).extractLsb' 0 5 = t ∧
    (word b n m t k).extractLsb' 12 1 = k := by
  cases b <;> unfold word <;> bv_normalize

theorem word_eq_iff (b c : Bool) (n m t n' m' t' : BitVec 5) (k k' : BitVec 1) :
    word b n m t k = word c n' m' t' k' ↔ b=c ∧ n=n' ∧ m=m' ∧ t=t' ∧ k=k' := by
  constructor
  · intro eq
    obtain ⟨b0,n0,m0,t0,k0⟩ := word_fields b n m t k
    rw [eq] at b0 n0 m0 t0 k0
    obtain ⟨b1,n1,m1,t1,k1⟩ := word_fields c n' m' t' k'
    exact ⟨b0.symm.trans b1,n0.symm.trans n1,m0.symm.trans m1,t0.symm.trans t1,k0.symm.trans k1⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    rfl

theorem raw_count : 2 * (2^5)^3 * 2 = 131072 := by decide

#print axioms word_eq_iff
#print axioms word_numeric
#print axioms complete
#print axioms word_fields
#print axioms fixed
#print axioms decode_all
end HOLBridge.FamilyMemory
