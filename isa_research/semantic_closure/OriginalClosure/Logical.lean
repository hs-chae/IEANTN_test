import LCMClosure.DecodeStore

namespace OriginalClosure.Logical
open Arm64
set_option maxHeartbeats 8000000

def word (sf : BitVec 1) (op : BitVec 2) (N : BitVec 1)
    (r s : BitVec 6) (n d : BitVec 5) : BitVec 32 :=
  sf ++ op ++ 0b100100#6 ++ N ++ r ++ s ++ n ++ d

private theorem fixed (sf : BitVec 1) (op : BitVec 2) (N : BitVec 1)
    (r s : BitVec 6) (n d : BitVec 5) : word sf op N r s n d &&& 0x1f800000#32 = 0x12000000#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  interval_cases j <;> unfold word <;> bv_normalize

def rotation (N : Bool) (s r : BitVec 6) := r &&& decodeBitMasksLevels N s

def allocated (sf N : Bool) (s : BitVec 6) : Bool :=
  (sf || !N) && (s &&& decodeBitMasksLevels N s != decodeBitMasksLevels N s)

def action (sf : BitVec 1) (op : BitVec 2) (N : BitVec 1) (r s : BitVec 6)
    (n d : BitVec 5) : Instr :=
  .logicalImm (RegWidth.ofBool (sf.getLsbD 0)) (LogicalOp.ofBits op false)
    (if op == 3#2 then Reg.fromZRBits d else Reg.fromSPBits d) (Reg.fromZRBits n)
    (decodeBitMasksVal (N.getLsbD 0) s r)

/-- The full original decode result, not just its acceptance bit. -/
theorem decode_fields (sf : BitVec 1) (op : BitVec 2) (N : BitVec 1)
    (r s : BitVec 6) (n d : BitVec 5) :
    decode (word sf op N r s n d) =
      if allocated (sf.getLsbD 0) (N.getLsbD 0) s &&
          ((r &&& ~~~(decodeBitMasksLevels (N.getLsbD 0) s)) == 0)
      then some (action sf op N r s n d) else none := by
  have g251 : ((word sf op N r s n d) == 0xd503201f#32) = false := LCMClosure.Store.rejectWord _ _ _ _ (fixed ..) (by decide)
  have g255 : (((word sf op N r s n d) &&& 0xffe0001f#32) == 0xd4000001#32) = false := LCMClosure.Store.rejectMask _ _ _ _ _ (fixed ..) (by decide)
  have g257 : (((word sf op N r s n d) &&& 0xffe0001f#32) == 0xd4200000#32) = false := LCMClosure.Store.rejectMask _ _ _ _ _ (fixed ..) (by decide)
  have g261 : (((word sf op N r s n d) &&& 0xfffff01f#32) == 0xd503201f#32) = false := LCMClosure.Store.rejectMask _ _ _ _ _ (fixed ..) (by decide)
  have g267 : (((word sf op N r s n d) &&& 0xffff0000#32) == 0x00000000#32 && (word sf op N r s n d) != 0#32) = false := by
    rw [LCMClosure.Store.rejectMask _ _ _ _ _ (fixed sf op N r s n d) (by decide)]
    rfl
  have g271 : (((word sf op N r s n d) &&& 0xffffffe0#32) == 0xd50b7420#32) = false := LCMClosure.Store.rejectMask _ _ _ _ _ (fixed ..) (by decide)
  have g275 : (((word sf op N r s n d) &&& 0x1f000000#32) == 0x10000000#32) = false := LCMClosure.Store.rejectMask _ _ _ _ _ (fixed ..) (by decide)
  have g287 : (((word sf op N r s n d) &&& 0x1f800000#32) == 0x11000000#32) = false := LCMClosure.Store.rejectMask _ _ _ _ _ (fixed ..) (by decide)
  have g297 : (((word sf op N r s n d) &&& 0x1f800000#32) == 0x12000000#32) = true := beq_iff_eq.mpr (fixed ..)
  have field0 : (word sf op N r s n d).getLsbD 31 = sf.getLsbD 0 := by unfold word; bv_normalize
  have field1 : (word sf op N r s n d).getLsbD 22 = N.getLsbD 0 := by unfold word; bv_normalize
  have field2 : (word sf op N r s n d).extractLsb' 29 2 = op := by unfold word; bv_normalize
  have field3 : (word sf op N r s n d).extractLsb' 10 6 = s := by unfold word; bv_normalize
  have field4 : (word sf op N r s n d).extractLsb' 16 6 = r := by unfold word; bv_normalize
  have field5 : (word sf op N r s n d).extractLsb' 5 5 = n := by unfold word; bv_normalize
  have field6 : (word sf op N r s n d).extractLsb' 0 5 = d := by unfold word; bv_normalize
  simp only [decode,g251,g255,g257,g261,g267,g271,g275,g287,g297,field0,field1,field2,field3,field4,
    field5,field6,Bool.false_eq_true,↓reduceIte,decodeBitMasks,decodeBitMasksValid,allocated,action]
  cases sf.getLsbD 0 <;> cases N.getLsbD 0 <;>
    (repeat' split) <;> simp_all

theorem normalized_value (N : Bool) (s r : BitVec 6) :
    decodeBitMasksVal N s (rotation N s r) = decodeBitMasksVal N s r := by
  unfold rotation decodeBitMasksVal
  simp only [BitVec.and_assoc,BitVec.and_self]

theorem normalized_bits (r mask : BitVec 6) : (r &&& mask) &&& ~~~mask = 0 := by
  rw [BitVec.and_assoc,BitVec.and_not_self]; exact BitVec.and_zero

/-- A constructive recovery for all allocated raw logical immediates: replacing only
    the redundant high rotation bits makes the pinned original decoder return the
    correct register/width/operator action with its unchanged immediate value. -/
theorem normalize_decode (sf : BitVec 1) (op : BitVec 2) (N : BitVec 1)
    (r s : BitVec 6) (n d : BitVec 5) :
    decode (word sf op N (rotation (N.getLsbD 0) s r) s n d) =
      if allocated (sf.getLsbD 0) (N.getLsbD 0) s then some (action sf op N r s n d) else none := by
  rw [decode_fields]
  have canon := normalized_bits r (decodeBitMasksLevels (N.getLsbD 0) s)
  change (rotation (N.getLsbD 0) s r &&& ~~~decodeBitMasksLevels (N.getLsbD 0) s) = 0 at canon
  rw [canon]
  simp only [beq_self_eq_true, Bool.and_true, action, normalized_value]

end OriginalClosure.Logical
