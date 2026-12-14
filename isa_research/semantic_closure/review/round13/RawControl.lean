import OriginalClosure.FPControlApplication
import FreshFP.FFTImage
import FreshFP.ScalarImage
import FreshFP.FftwImage
import FreshFP.NuImage

namespace RoundThirteen
open FreshFP OriginalClosure OriginalClosure.FPControl
set_option maxRecDepth 131072
set_option maxHeartbeats 5000000

/-- The diagram-checked masks can be evaluated without re-running the XML parser at each address. -/
def rawTag (f : Form) (w : BitVec 32) : Bool :=
  w &&& BitVec.ofNat 32 (code f).mask == BitVec.ofNat 32 (code f).value

private theorem tag_eq (f : Form) (w : BitVec 32) : rawTag f w=accepts f w := by
  simp [rawTag,accepts,layout_eq]

def tagAt (im : Image) (f : Form) (i : Nat) := (Scalar.wordAt im i).any (rawTag f)

def tableTag : Form → Option Strict.Op → Bool
  | .compareRegs, some (.cmp ..) => true
  | .select, some (.select ..) => true
  | _,_ => false

def checkedRow (im : Image) (i : Nat) (old : Option Strict.Op) :=
  (tagAt im .compareRegs i == tableTag .compareRegs old) &&
  (tagAt im .compareZero i == tableTag .compareZero old) &&
  (tagAt im .select i == tableTag .select old)

private theorem strict_all : Scalar.bound (checkedRow strictNu) strictCode=true := by
  rw [show strictCode=Strict.decodedNu from Strict.checkedDecode]
  decide +kernel

private theorem first_byte {im : Image} {i : Nat} {w : BitVec 32} (hw : Scalar.wordAt im i=some w) :
    4*i < im.text.size := by
  cases first : im.text[4*i]? with
  | none => simp [Scalar.wordAt,first] at hw
  | some b => exact (Array.getElem?_eq_some_iff.mp first).1

/-- At every physical word in the strict image, in both directions, including
    words whose table entry has no instruction or an unrelated instruction. -/
theorem raw_iff_table (f : Form) (i : Nat) (w : BitVec 32) (hw : Scalar.wordAt strictNu i=some w) :
    accepts f w=tableTag f (strictCode[i]?.join) := by
  have bound := first_byte hw
  have len : strictNu.text.size=676 := by decide +kernel
  have size : strictCode.size=169 := by rw [show strictCode=Strict.decodedNu from Strict.checkedDecode]; decide
  have hi : i < strictCode.size := by omega
  have index : strictCode[i]?=some strictCode[i] := Array.getElem?_eq_getElem hi
  have all := Scalar.bound_at strict_all index
  simp only [checkedRow,Bool.and_eq_true,beq_iff_eq,tagAt,hw,Option.any_some,tag_eq] at all
  rw [index]
  cases f with
  | compareRegs => exact all.1.1
  | compareZero => exact all.1.2
  | select => exact all.2

/-- The positive-only source row admits a falsified classification of the real
    first compare. The two-sided check rejects that alteration at its actual bytes. -/
theorem mislabeled_control :
    Scalar.wordAt strictNu 26=some 0x1e652290 ∧ accepts .compareRegs 0x1e652290=true ∧
    FPControl.row strictNu 26 none=true ∧ checkedRow strictNu 26 none=false := by
  refine ⟨by decide +kernel,?_,rfl,by decide +kernel⟩
  exact (tag_eq .compareRegs 0x1e652290).symm.trans (by decide +kernel)


#print axioms raw_iff_table
end RoundThirteen
