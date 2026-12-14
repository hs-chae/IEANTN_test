import AslClosure.WalkPtw

namespace AslClosure.Ports.Tables.Read
open BinaryLCM BinaryLCM.ASL Offside
set_option maxRecDepth 50000

open Lean Elab Command WalkInputs in
run_cmd do
  let some v := (← getConstInfo ``SharedDocument.raw0).value? true | throwError "missing archive"
  let .lit (.strVal raw) := v | throwError "missing bytes"
  unless raw.toUTF8.extract haveNvSpan.1 haveNvSpan.2 == haveNvRaw.toUTF8 &&
      Stage.Syntax.archiveCharacters haveNvRaw == some (String.intercalate "\n" haveNv) do
    throwError "wrong nested virtualization source"
  let some text := Stage.Syntax.archiveCharacters FlagInputs.walkRaw | throwError "bad walk"
  let rows := text.splitOn "\n"
  let start := rows.findIdx (fun r => r.trimAscii.toString == "repeat")
  unless rows[start-1]? == some nvSetup do throwError "wrong pre-loop nested virtualization setting"

def nvPath := Stage.Syntax.source WalkInputs.haveNv "boolean HaveNVExt()"
private def nvCode := asl_checked_code% nvPath
theorem nv_parsed : nvPath = some nvCode := by rfl

private def nvSvc (revision : Option Bool) : Service Unit Bool where
  condition _ _ := none
  «matches» _ _ _ := none
  atom ts _ := do
    guard (ts == ["return","HasArchVersion","(","ARMv8p3",")","&","&","boolean","IMPLEMENTATION_DEFINED",
      "\"","Has","Nested","Virtualization","\""])
    if ← revision then none else return .returned () false

noncomputable def hasNv : Option Bool := do
  let .returned _ b ← (← nvPath).run (nvSvc (version 3)) () | none
  return b

private theorem no_v83 : version 3 = some false := by
  rw [version,LanguageReference.Image.«BinaryLCM.ASL.Platform.Configuration.boolResult».corresponds,
    Platform.Configuration.boolResult,Platform.Configuration.call_cache]; rfl

theorem no_nv : hasNv = some false := by rw [hasNv,nv_parsed,no_v83]; rfl

noncomputable def nvEffect : Option Bool := do
  let [(_,row)] := Lexer.lines WalkInputs.nvSetup | none
  guard (row == ["apply_nvnv1_effect","=","HaveNVExt","(",")","&","&","EL2Enabled","(",")","&","&","HCR_EL2.",
    "<","NV",",","NV1",">","=","=","'11'","&","&","S1TranslationRegime","(",")","=","=","EL1","&","&","!","secondstage",";"])
  if ← hasNv then none else some false

theorem no_effect : nvEffect = some false := by rw [nvEffect,no_nv]; rfl

end AslClosure.Ports.Tables.Read
