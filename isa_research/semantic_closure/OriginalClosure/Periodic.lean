import OriginalClosure.BitMask

namespace OriginalClosure.Logical
open Arm64

theorem periodic_bit {j : Nat} (hj : j < 64) (N : Bool) (s r : BitVec 6) :
    (periodicBits N s r).getLsbD j =
      decide ((j + r.toNat) % elementWidth N s ≤ s.toNat % elementWidth N s) := by
  simp only [periodicBits, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  simp only [List.getElem?_ofFn, dite_eq_left hj, Option.getD_some]

/-- Recovered encodings use a mask whose every bit is determined by its
    position in the cyclic run, independent of the native mask generator. -/
theorem normalized_action (sf : BitVec 1) (op : BitVec 2) (N : BitVec 1)
    (r s : BitVec 6) (n d : BitVec 5)
    (valid : allocated (sf.getLsbD 0) (N.getLsbD 0) s = true) :
    decode (word sf op N (rotation (N.getLsbD 0) s r) s n d) =
      some (.logicalImm (.ofBool (sf.getLsbD 0)) (.ofBits op false)
        (if op == 3#2 then Reg.fromZRBits d else Reg.fromSPBits d) (.fromZRBits n)
        (periodicBits (N.getLsbD 0) s r)) := by
  have valid64 : allocated true (N.getLsbD 0) s = true := by
    unfold allocated at valid ⊢
    simpa using (Bool.and_eq_true_iff.mp valid).2
  rw [normalize_decode, ite_eq_left valid]
  simp only [action, mask_for_all _ _ _ valid64]

end OriginalClosure.Logical
