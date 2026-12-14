import AslClosure.StageBodies
import ASL.PlatformConfiguration

namespace AslClosure.Ports.Stage.Syntax
open BinaryLCM.ASL Offside

/-- Decode the four XML tags and three character references occurring in
these five archived <pstext> elements. Reject a missing or repeated boundary. -/
private def characters (raw : String) : Option String := do
  let [_,tail] := raw.splitOn "<pstext " | none
  let [body,_] := tail.splitOn "</pstext>" | none
  let _ :: chunks := body.splitOn ">" | none
  let head :: tags := (String.intercalate ">" chunks).splitOn "<" | none
  let text ← tags.foldlM (init := head) fun acc chunk => do
    let tag :: rest := chunk.splitOn ">" | none
    guard (!rest.isEmpty && (tag.startsWith "a " || tag.startsWith "anchor " ||
      tag == "/a" || tag == "/anchor"))
    return acc ++ String.intercalate ">" rest
  return ((((text.replace "\r\n" "\n").replace "&lt;" "<").replace "&gt;" ">").replace "&amp;" "&")

open Lean Meta Elab Command StageBodies in
run_cmd do
  let some value := (← getConstInfo ``SharedDocument.raw0).value? true | throwError "archived XML missing"
  let .lit (.strVal raw) := value | throwError "expected original XML literal"
  let bytes := raw.toUTF8
  for (span,fragment,rows) in [(firstStageTranslateSpan,firstStageTranslateRaw,firstStageTranslate),
      (checkAndUpdateDescriptorSpan,checkAndUpdateDescriptorRaw,checkAndUpdateDescriptor),
      (checkPermissionSpan,checkPermissionRaw,checkPermission),
      (accessIsPrivilegedSpan,accessIsPrivilegedRaw,accessIsPrivileged),
      (accessUsesELSpan,accessUsesELRaw,accessUsesEL)] do
    unless bytes.extract span.1 span.2 == fragment.toUTF8 &&
        characters fragment == some (String.intercalate "\n" rows) do
      throwError "XML text mismatch at original byte offset {span.1}"

/-- Keep the indentation of an if/elsif guard that crosses an original line
break after a closed parenthesized subexpression, before the 'then' token. -/
private def joinGuards (rows : List Line) : Option (List Line) := do
  let (back,pending) := rows.foldl (init := (([],none) : List Line × Option Line)) fun (back,pending) row =>
    let r := pending.map (fun p => (p.1,p.2 ++ row.2)) |>.getD row
    if (r.2.head? == some "if" || r.2.head? == some "elsif") && !r.2.contains "then" then
      (back,some r)
    else (r::back,none)
  guard pending.isNone
  return back.reverse

def source (rows : List String) (header : String) : Option Code := do
  Platform.Configuration.body (← joinGuards (rows.flatMap Lexer.lines)) header

def updatePath := source StageBodies.checkAndUpdateDescriptor
  "FaultRecord AArch64.CheckAndUpdateDescriptor(DescriptorUpdate result, FaultRecord fault, boolean secondstage, bits(64) vaddress, AccType acctype, boolean iswrite, boolean s2fs1walk, boolean hwupdatewalk)"

def permissionPath := source StageBodies.checkPermission
  "FaultRecord AArch64.CheckPermission(Permissions perms, bits(64) vaddress, integer level, bit NS, AccType acctype, boolean iswrite)"

def firstPath := source StageBodies.firstStageTranslate
  "AddressDescriptor AArch64.FirstStageTranslate(bits(64) vaddress, AccType acctype, boolean iswrite, boolean wasaligned, integer size)"

def privilegePath := source StageBodies.accessIsPrivileged "boolean AArch64.AccessIsPrivileged(AccType acctype)"
def levelPath := source StageBodies.accessUsesEL "bits(2) AArch64.AccessUsesEL(AccType acctype)"

def archiveCharacters := characters

end AslClosure.Ports.Stage.Syntax
