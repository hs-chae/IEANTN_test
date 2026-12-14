import AslClosure.StageSyntax
import AslClosure.StageInput
import AslClosure.ControlReg

namespace AslClosure.Ports.Cache
open BinaryLCM.ASL Offside
set_option maxRecDepth 60000
set_option maxHeartbeats 16000000

open Lean Meta Elab Command StageBodies in
run_cmd do
  let some value := (← getConstInfo ``SharedDocument.raw0).value? true | throwError "missing archive"
  let .lit (.strVal raw) := value | throwError "missing archive bytes"
  let bytes := raw.toUTF8
  for (span,fragment,rows) in [(s1AttrDecodeSpan,s1AttrDecodeRaw,s1AttrDecode),
      (s1CacheDisabledSpan,s1CacheDisabledRaw,s1CacheDisabled),(longConvertAttrsHintsSpan,longConvertAttrsHintsRaw,longConvertAttrsHints),
      (memAttrDefaultsSpan,memAttrDefaultsRaw,memAttrDefaults),(mAIRSpan,mAIRRaw,mAIR)] do
    unless bytes.extract span.1 span.2 == fragment.toUTF8 &&
        Stage.Syntax.archiveCharacters fragment == some (String.intercalate "\n" rows) do
      throwError "cache, MAIR or attribute source mismatch at byte offset {span.1}"
  for decl in cacheConstants do
    unless [s1AttrDecodeRaw,longConvertAttrsHintsRaw,memAttrDefaultsRaw].any
      (fun body => body.contains ("hover=\"" ++ decl ++ "\"")) do
      throwError "attribute encoding absent from the acquired source: {decl}"

inductive Proc | indexed | current | disabled | hints | defaults | decode deriving DecidableEq
def path : Proc → Option Code
  | .indexed => Stage.Syntax.source StageBodies.mAIR "MAIRType MAIR[bits(2) regime]"
  | .current => Stage.Syntax.source StageBodies.mAIR "MAIRType MAIR[]"
  | .disabled => Stage.Syntax.source StageBodies.s1CacheDisabled "boolean S1CacheDisabled(AccType acctype)"
  | .hints => Stage.Syntax.source StageBodies.longConvertAttrsHints "MemAttrHints LongConvertAttrsHints(bits(4) attrfield, AccType acctype)"
  | .defaults => Stage.Syntax.source StageBodies.memAttrDefaults "MemoryAttributes MemAttrDefaults(MemoryAttributes memattrs)"
  | .decode => Stage.Syntax.source StageBodies.s1AttrDecode "MemoryAttributes AArch64.S1AttrDecode(bits(2) SH, bits(3) attr, AccType acctype)"

private def indexed := asl_checked_code% (path .indexed)
private def current := asl_checked_code% (path .current)
private def disabled := asl_checked_code% (path .disabled)
private def hints := asl_checked_code% (path .hints)
private def defaults := asl_checked_code% (path .defaults)
private def decode := asl_checked_code% (path .decode)

def code : Proc → Code | .indexed => indexed | .current => current | .disabled => disabled | .hints => hints
                       | .defaults => defaults | .decode => decode

theorem parsed (p : Proc) : path p = some (code p) := by cases p <;> rfl

def layout := parseLayouts StageInput.cacheFields
theorem layout_bound : layout = some [⟨"SCTLR_EL1",.any,[("WXN",19),("I",12),("C",2)]⟩] := by decide +kernel

def constants : Option (List (String × BitVec 2)) :=
  StageBodies.cacheConstants.mapM fun row => do
    let [(0,["constant","bits","(","2",")",name,"=",lit])] := Lexer.lines row | none
    let (2,v) ← Lexer.literal lit | none
    return (name,BitVec.ofNat 2 v)

theorem constants_bound : constants = some [("MemAttr_NC",0),("MemAttr_WT",2),("MemAttr_WB",3),
    ("MemHint_No",0),("MemHint_RWA",3)] := by decide +kernel

end AslClosure.Ports.Cache
