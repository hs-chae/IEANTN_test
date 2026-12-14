import InterleavedLayout

namespace HOLBridge.Physical.Interleaved
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open StructureOne (storeVec width)

/-- Swapping disjoint patches remains valid when the architectural address wraps. -/
private theorem patches (q : Bool) (a : BitVec 64) (j : Nat) (lo : width q≤j)
    (hi : j+width q≤2^64) (u v : BitVec 128) (bs : BitVec 64 → BitVec 8) :
    storeVec q a u (storeVec q (a+BitVec.ofNat 64 j) v bs)=
    storeVec q (a+BitVec.ofNat 64 j) v (storeVec q a u bs) := by
  have pos : 0<width q := by cases q <;> decide
  funext x
  by_cases first : (x-a).toNat<width q
  · have second : ¬(x-(a+BitVec.ofNat 64 j)).toNat<width q := by
      intro overlap
      have back : x-a=(x-(a+BitVec.ofNat 64 j))+BitVec.ofNat 64 j := by
        rw [←BitVec.sub_sub,BitVec.sub_add_cancel]
      have val := congrArg BitVec.toNat back
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j<2^64 by omega),
        Nat.mod_eq_of_lt (by omega)] at val
      omega
    cases q <;> simp only [storeVec,width,WideByteMap.writeSpan,Bool.false_eq_true,↓reduceIte] at first second ⊢ <;>
      simp only [first,second,↓reduceIte]
  · cases q <;> simp only [storeVec,width,WideByteMap.writeSpan,Bool.false_eq_true,↓reduceIte] at first ⊢ <;>
      simp only [first,↓reduceIte]

theorem reverse2 (q : Bool) (a : BitVec 64) (x y : BitVec 128) (bs : BitVec 64 → BitVec 8) :
    storeVec q a x (storeVec q (a+BitVec.ofNat 64 (width q)) y bs)=
    storeVec q (a+BitVec.ofNat 64 (width q)) y (storeVec q a x bs) :=
  patches q a _ (by omega) (by cases q <;> decide) x y bs

theorem reverse3 (q : Bool) (a : BitVec 64) (x y z : BitVec 128) (bs : BitVec 64 → BitVec 8) :
    let delta := BitVec.ofNat 64 (width q)
    storeVec q a x (storeVec q (a+delta) y (storeVec q (a+(delta+delta)) z bs))=
    storeVec q (a+(delta+delta)) z (storeVec q (a+delta) y (storeVec q a x bs)) := by
  dsimp only
  rw [reverse2 q a]
  have twice : BitVec.ofNat 64 (2*width q)=BitVec.ofNat 64 (width q)+BitVec.ofNat 64 (width q) := by cases q <;> rfl
  rw [←twice,patches q a (2*width q) (by omega) (by cases q <;> decide),twice,←BitVec.add_assoc,reverse2 q (a+_)]

#print axioms reverse2
#print axioms reverse3
end HOLBridge.Physical.Interleaved
