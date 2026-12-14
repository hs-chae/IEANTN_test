import OriginalClosure.FPControlWords
import SemanticFP.Controls
import AslClosure.Condition

namespace OriginalClosure.FPControl
open BinaryLCM.ASL

def condition (cc : BitVec 4) (flags : Nat) :=
  AslClosure.Legacy.Condition.sourced
    ⟨cc,flags.testBit 3,flags.testBit 2,flags.testBit 1,flags.testBit 0⟩

private def boolCondition (cc : BitVec 4) (n z c v : Bool) : Bool :=
  let k := cc.toNat
  let base := match k/2%8 with
    | 0 => z | 1 => c | 2 => n | 3 => v | 4 => c && !z
    | 5 => n == v | 6 => n == v && !z | _ => true
  if k.testBit 0 && k%16 != 15 then !base else base

theorem all_conditions (cc : BitVec 4) (flags : Nat) :
    condition cc flags = SemanticFP.Arm.condHolds cc.toNat flags := by
  unfold condition
  rw [AslClosure.Legacy.Condition.sourced_equal,BinaryLCM.LanguageReference.condition,
    AslClosure.Legacy.Condition.parses]
  have casesChecked : ∀ (k : BitVec 4) (n z c v : Bool),
      (Control.execute Control.procedure ⟨k,n,z,c,v⟩).getD false = boolCondition k n z c v := by
    decide +kernel
  apply casesChecked

end OriginalClosure.FPControl
