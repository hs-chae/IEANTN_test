import ASLLang.ArithmeticLegacy
import ASL.StaticHelpers

namespace BinaryLCM.LanguageReference
open BinaryLCM.ASL

/-- Use the ACL2 typed primitive only on a well-formed legacy bitvector. Width
zero and values that do not fit their declared width fail before conversion. -/
def staticUInt (n x : Nat) : Option Local.Value := do
  guard (0 < n && x < 2^n)
  return .num (Arithmetic.readUInt (BitVec.ofNat n x)).toNat

theorem staticUInt_equal :
    staticUInt = fun n x => StaticHelpers.sourceCall "UInt" [.bits n x] := by
  funext n x
  rw [StaticHelpers.call_eq]
  by_cases h : 0 < n ∧ x < 2^n
  · simp [staticUInt,Local.call,h.1,h.2,Arithmetic.readUInt_eq,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt h.2]
  · simp [staticUInt,Local.call,h,guard,failure]

end BinaryLCM.LanguageReference
