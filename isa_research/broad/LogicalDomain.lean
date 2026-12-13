import Arm64.Trusted.ISA.Semantics
import Std.Tactic.BVDecide
namespace ISACampaign.Logical
open Arm64
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def logicalWord (sf : BitVec 1) (op : BitVec 2) (N : BitVec 1)
    (r s : BitVec 6) (rn rd : BitVec 5) : BitVec 32 :=
  sf ++ op ++ 0b100100#6 ++ N ++ r ++ s ++ rn ++ rd

/-- Release-2019 validity: the scale comes from HighestSetBit(N:NOT(imms)).
    Rotation uses the low scale bits. No validity condition refers to immr. -/
def levels (N : Bool) (s : BitVec 6) : BitVec 6 :=
  if N then 63 else if s < 32 then 31 else if s < 48 then 15
  else if s < 56 then 7 else if s < 60 then 3 else if s < 62 then 1 else 0

def armAllocated (sf N : Bool) (s : BitVec 6) : Bool :=
  (sf || !N) && (s &&& levels N s != levels N s)

theorem originalLevels (N : Bool) (s : BitVec 6) :
    decodeBitMasksLevels N s = levels N s := by
  unfold decodeBitMasksLevels levels
  bv_decide

/-- The exact acceptance predicate of the pinned original decoder for the entire raw family. -/
theorem logicalDomain (sf : BitVec 1) (op : BitVec 2) (N : BitVec 1)
    (r s : BitVec 6) (n d : BitVec 5) :
    (decode (logicalWord sf op N r s n d)).isSome =
      (armAllocated (sf.getLsbD 0) (N.getLsbD 0) s &&
        ((r &&& ~~~(levels (N.getLsbD 0) s)) == 0)) := by
  have g251 : ((logicalWord sf op N r s n d) == 0xd503201f#32) = false := by unfold logicalWord; bv_decide
  have g255 : (((logicalWord sf op N r s n d) &&& 0xffe0001f#32) == 0xd4000001#32) = false := by unfold logicalWord; bv_decide
  have g257 : (((logicalWord sf op N r s n d) &&& 0xffe0001f#32) == 0xd4200000#32) = false := by unfold logicalWord; bv_decide
  have g261 : (((logicalWord sf op N r s n d) &&& 0xfffff01f#32) == 0xd503201f#32) = false := by unfold logicalWord; bv_decide
  have g267 : (((logicalWord sf op N r s n d) &&& 0xffff0000#32) == 0x00000000#32 && (logicalWord sf op N r s n d) != 0#32) = false := by unfold logicalWord; bv_decide
  have g271 : (((logicalWord sf op N r s n d) &&& 0xffffffe0#32) == 0xd50b7420#32) = false := by unfold logicalWord; bv_decide
  have g275 : (((logicalWord sf op N r s n d) &&& 0x1f000000#32) == 0x10000000#32) = false := by unfold logicalWord; bv_decide
  have g287 : (((logicalWord sf op N r s n d) &&& 0x1f800000#32) == 0x11000000#32) = false := by unfold logicalWord; bv_decide
  have g297 : (((logicalWord sf op N r s n d) &&& 0x1f800000#32) == 0x12000000#32) = true := by unfold logicalWord; bv_decide
  have field0 : (logicalWord sf op N r s n d).getLsbD 31 = sf.getLsbD 0 := by unfold logicalWord; bv_decide
  have field1 : (logicalWord sf op N r s n d).getLsbD 22 = N.getLsbD 0 := by unfold logicalWord; bv_decide
  have field2 : (logicalWord sf op N r s n d).extractLsb' 29 2 = op := by unfold logicalWord; bv_decide
  have field3 : (logicalWord sf op N r s n d).extractLsb' 10 6 = s := by unfold logicalWord; bv_decide
  have field4 : (logicalWord sf op N r s n d).extractLsb' 16 6 = r := by unfold logicalWord; bv_decide
  have field5 : (logicalWord sf op N r s n d).extractLsb' 5 5 = n := by unfold logicalWord; bv_decide
  have field6 : (logicalWord sf op N r s n d).extractLsb' 0 5 = d := by unfold logicalWord; bv_decide
  simp only [decode, g251, g255, g257, g261, g267, g271, g275, g287, g297, field0, field1, field2, field3, field4, field5, field6, Bool.false_eq_true, ↓reduceIte, decodeBitMasks, decodeBitMasksValid, originalLevels, armAllocated]
  split <;> rename_i h
  · simp_all
  · split <;> rename_i h2 <;> simp_all
    cases hs : sf.getLsbD 0 <;> simp_all

theorem minimizedWitness :
    decode 0x1202f000 = none ∧
    (decode 0x1200f000).isSome = true ∧ armAllocated false false 60 = true := by decide +kernel

def parameterCounts : Nat × Nat × Nat := Id.run do
  let mut allocatedCanonical := 0
  let mut allocatedAlias := 0
  let mut reserved := 0
  for sf in [false,true] do
    for N in [false,true] do
      for ri in List.range 64 do
        for si in List.range 64 do
          let s := BitVec.ofNat 6 si
          if !armAllocated sf N s then reserved := reserved+1
          else if BitVec.ofNat 6 ri &&& ~~~(levels N s) == 0 then
            allocatedCanonical := allocatedCanonical+1
          else allocatedAlias := allocatedAlias+1
  return (allocatedCanonical, allocatedAlias, reserved)

theorem parameterCounts_exact : parameterCounts = (6636,4692,5056) := by decide +kernel

end ISACampaign.Logical
