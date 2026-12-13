import AslClosure.Procedures

namespace AslClosure.Legacy
open BinaryLCM.ASL
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private def replaceFirst (old fresh : List Char) : List Char → List Char
  | [] => []
  | c::cs => if old.isPrefixOf (c::cs) then fresh ++ (c::cs).drop old.length
    else c :: replaceFirst old fresh cs

private def shiftedText := String.ofList (replaceFirst "return ShiftType_LSL;".toList
  "return ShiftType_ROR;".toList Inputs.decodeShift.toList)

/-- Change the first actual return label in the official procedure source. Keep all other
statements, bit patterns, formal arguments and enum declarations. -/
def changedShift : Option Local.Value := do
  let lib ← compileLib shiftedText
    Inputs.decodeRegExtend Input.shiftEnum Input.extendEnum
  returned standard lib "DecodeShift" 2 0

theorem changed_shift_at_orr_entry :
    (Local.frozenEnv 0).lookup "shift" = some (.bits 2 0) ∧
    (Local.frozenEnv 0).lookup "shift_type" = some (.enum "ShiftType_LSL") ∧
    decodeHelper "DecodeShift" 2 0 = some (.enum "ShiftType_LSL") ∧
    changedShift = some (.enum "ShiftType_ROR") := by
  refine ⟨by decide +kernel,by decide +kernel,(shift_all 0).trans rfl,?_⟩
  let labels := ["ShiftType_ROR","ShiftType_LSR","ShiftType_ASR","ShiftType_ROR"]
  let changed : Library := {standardLibrary with functions :=
    [("DecodeShift",proc "DecodeShift" "ShiftType" 2 labels),
     ("DecodeRegExtend",proc "DecodeRegExtend" "ExtendType" 3 exts)]}
  have parsed : compileLib shiftedText
      Inputs.decodeRegExtend Input.shiftEnum Input.extendEnum = some changed := by rfl
  rw [changedShift,parsed]
  change returned standard changed "DecodeShift" 2 0 = _
  rw [table_call _ _ "ShiftType" 2 0 labels (by rfl) body_dispatch.1 (by decide)]
  rfl

/-- Total caller-frame restoration and no execution after an early function return. Global
writes performed first remain visible in the caller, including with arbitrary old values. -/
theorem function_effect (x : Nat) (a : Value) (locals : List Scope) (table : Scope) :
    let proc : Procedure := ⟨"f",[("op",Ty.bits 2)],.bits 2,
      .seq (.set "global" (.var "op")) (.seq (.ret (.var "op")) .unpred)⟩
    x < 4 → call standard proc ⟨locals,[("global",a)],table⟩ [.bits 2 x] =
      some (.bits 2 x,⟨locals,[("global",.bits 2 x),("global",a)],table⟩) := by
  dsimp only
  intro h
  simp [call,bindArgs,accepts,h,guard,run,child,Env.assign,Env.find,Expr.eval,
    exitScope,writeScopes,standard,List.findSome?]

end AslClosure.Legacy
