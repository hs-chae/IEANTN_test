import ASL.PlatformQuote
import ASL.ShiftSource

namespace BinaryLCM.ASL.ShiftZero
open Offside
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def chooser (key : String) (v : String) : Tokens → Tokens → Unit → Option Bool
  | [k], [p], _ => if k = key then some (p == v) else none
  | _, _, _ => none

private def lslPath := procedure Source.lslText "bits(N) LSL(bits(N) x, integer shift)"
private def lslCode := asl_checked_code% lslPath
private theorem lsl_checked : lslPath = some lslCode := by rfl

private def lslService (x : BitVec 64) (amount : Nat) : Service (Option (BitVec 64)) (BitVec 64) where
  condition ts _ := match ts with
    | ["shift","=","=",n] => (Lexer.decimal n).map (amount == ·)
    | _ => none
  «matches» := fun _ _ _ => none
  atom ts s := do
    match ts with
    | ["assert","shift",">","=",n] => guard ((← Lexer.decimal n) ≤ amount); return .next s
    | ["result","=","x"] => return .next (some x)
    | ["return","result"] => return .returned s (← s)
    | _ => none

private def lsl (x : BitVec 64) (amount : Nat) : Option (BitVec 64) := do
  let p ← lslPath
  let .returned _ v ← p.run (lslService x amount) none | none
  return v

private theorem lsl_zero (x : BitVec 64) : lsl x 0 = some x := by rw [lsl,lsl_checked]; rfl

private def shiftPath := procedure Source.shiftText "bits(N) ShiftReg(integer reg, ShiftType shiftype, integer amount)"
private def shiftCode := asl_checked_code% shiftPath
private theorem shift_checked : shiftPath = some shiftCode := by rfl

private def shiftService (read : Option (BitVec 64)) (ty : String) (amount : Nat) :
    Service (Option (BitVec 64)) (BitVec 64) where
  condition := fun _ _ => none
  «matches» ts lab _ := chooser "shiftype" ty ts lab ()
  atom ts s := do
    match ts with
    | ["bits","(","N",")","result","=","X","[","reg","]"] => return .next (some (← read))
    | ["result","=","LSL","(","result",",","amount",")"] => return .next (some (← lsl (← s) amount))
    | ["return","result"] => return .returned s (← s)
    | _ => none

def run (read : Option (BitVec 64)) (ty : String) (amount : Nat) : Option (BitVec 64) := do
  let p ← shiftPath
  let .returned _ v ← p.run (shiftService read ty amount) none | none
  return v

theorem run_zero (v : BitVec 64) : run (some v) "ShiftType_LSL" 0 = some v := by
  rw [run,shift_checked]
  change (lsl v 0).bind _ = _
  rw [lsl_zero]; rfl

end BinaryLCM.ASL.ShiftZero
