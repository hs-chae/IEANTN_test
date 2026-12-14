import WordBus
import Std.Tactic.BVDecide

namespace HOLBridge.WideByteMap
open Arm64 HOLBridge.DeepMind

def read64 (a : BitVec 64) (m : BitVec 64 → BitVec 8) : BitVec 64 :=
  m (a+7) ++ m (a+6) ++ m (a+5) ++ m (a+4) ++ m (a+3) ++ m (a+2) ++ m (a+1) ++ m (a+0)
def read128 (a : BitVec 64) (m : BitVec 64 → BitVec 8) : BitVec 128 := read64 (a+8) m ++ read64 a m

def writeSpan (bytes : Nat) (a : BitVec 64) (v : BitVec (bytes*8)) (m : BitVec 64 → BitVec 8) (q : BitVec 64) :=
  if (q-a).toNat<bytes then v.extractLsb' (8*(q-a).toNat) 8 else m q

theorem read64_eq (m : Mem Meta) (a : BitVec 64) : read64 a m.read8=m.read64 a := rfl
theorem read128_eq (m : Mem Meta) (a : BitVec 64) : read128 a m.read8=m.read128 a := rfl

theorem write64_eq [VmMeta Meta] (m : Mem Meta) (a v : BitVec 64) : writeSpan 8 a v m.read8=(m.write64 a v).read8 := by
  apply (write64_graph ..).mp
  unfold storeGraph
  apply (Logic.bus_iff ..).mpr
  change (∀ i : BitVec 3, writeSpan 8 a v m.read8 (laneAddress a i)=laneValue v i) ∧
    ∀ q : BitVec 64, (∀ i : BitVec 3, q≠laneAddress a i) → writeSpan 8 a v m.read8 q=m.read8 q
  constructor
  · intro i
    have delta : laneAddress a i-a=i.zeroExtend 64 := by unfold laneAddress; rw [BitVec.add_comm,BitVec.add_sub_cancel]
    have iz : (i.zeroExtend 64).toNat=i.toNat := BitVec.toNat_setWidth_of_le (by decide)
    simp only [writeSpan,delta,iz,ite_eq_left i.isLt]
    rfl
  · intro q sep
    have miss : ¬(q-a).toNat<8 := by
      intro h
      let i := BitVec.ofNat 3 (q-a).toNat
      have hi : i.toNat=(q-a).toNat := Nat.mod_eq_of_lt h
      have wide : i.zeroExtend 64=q-a := BitVec.eq_of_toNat_eq ((BitVec.toNat_setWidth_of_le (by decide : 3≤64)).trans hi)
      apply sep i
      rw [laneAddress,wide,BitVec.add_comm,BitVec.sub_add_cancel]
    exact ite_eq_right miss

private theorem slice (v : BitVec 128) (base pos : Nat) (h : pos+8≤64) :
    v.extractLsb' (base+pos) 8=(v.extractLsb' base 64).extractLsb' pos 8 := by
  ext j hj
  simp only [BitVec.getElem_extractLsb',BitVec.getLsbD_extractLsb',Nat.add_assoc]
  simp [show pos+j<64 by omega]

private theorem splitAt (x : BitVec 64) (v : BitVec 128) (old : BitVec 8) :
    (if x.toNat<16 then v.extractLsb' (8*x.toNat) 8 else old)=
    (if (x-8#64).toNat<8 then (v.extractLsb' 64 64).extractLsb' (8*(x-8#64).toNat) 8 else
      if x.toNat<8 then (v.extractLsb' 0 64).extractLsb' (8*x.toNat) 8 else old) := by
  let t := x.toNat
  have upper : t<2^64 := x.isLt
  have delta : (x-8#64).toNat=if t<8 then 2^64-8+t else t-8 := by
    rw [BitVec.toNat_sub]
    change (2^64-8+t)%2^64=_
    split <;> omega
  rw [delta]
  change (if t<16 then _ else _)=_
  by_cases low : t<8
  · rw [ite_eq_left low,ite_eq_left (show t<16 by omega),ite_eq_left low,ite_eq_right (show ¬2^64-8+t<8 by omega)]
    simpa only [Nat.zero_add] using slice v 0 (8*t) (by omega)
  · rw [ite_eq_right low,ite_eq_right low]
    by_cases high : t<16
    · rw [ite_eq_left high,ite_eq_left (show t-8<8 by omega)]
      have pos : 8*t=64+8*(t-8) := by omega
      change v.extractLsb' (8*t) 8=_
      rw [pos]
      exact slice v 64 (8*(t-8)) (by omega)
    · rw [ite_eq_right high,ite_eq_right (show ¬t-8<8 by omega)]

theorem write128_eq [VmMeta Meta] (m : Mem Meta) (a : BitVec 64) (v : BitVec 128) :
    writeSpan 16 a v m.read8=(m.write128 a v).read8 := by
  unfold Mem.write128
  rw [←write64_eq,←write64_eq]
  funext q
  have off : q-(a+8#64)=(q-a)-8#64 := (BitVec.sub_sub ..).symm
  simpa only [writeSpan,off] using splitAt (q-a) v (m.read8 q)

#print axioms write64_eq
#print axioms write128_eq
end HOLBridge.WideByteMap
