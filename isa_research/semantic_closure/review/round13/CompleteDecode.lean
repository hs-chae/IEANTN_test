import RawControl
namespace RoundThirteen
open FreshFP OriginalClosure OriginalClosure.FPControl

/-- The actual typed source decoder succeeds on exactly its image, including
    all operand and operation-body checks after the initial mask. -/
theorem decode_iff_accepts (f : Form) (w : BitVec 32) : (decode f w).isSome=accepts f w := by
  by_cases found : accepts f w=true
  · rw [found]
    cases f with
    | compareRegs =>
      obtain ⟨n,m,rfl⟩ := (reg_image w).mp found
      simp [reg_decode]
    | compareZero =>
      obtain ⟨n,rfl⟩ := (zero_image w).mp found
      simp [zero_decode]
    | select =>
      obtain ⟨d,n,m,c,rfl⟩ := (select_image w).mp found
      simp [select_decode]
  · have fail : accepts f w=false := Bool.eq_false_iff.mpr found
    simp [decode,fail]

theorem decoder_iff_table (f : Form) (i : Nat) (w : BitVec 32) (raw : Scalar.wordAt strictNu i=some w) :
    (decode f w).isSome=tableTag f (strictCode[i]?.join) :=
  (decode_iff_accepts f w).trans (raw_iff_table f i w raw)

#print axioms decoder_iff_table
end RoundThirteen
