import AslClosure.WalkIteration
import ASL.PlatformTranslation

namespace AslClosure.Ports.Tables.Post
open BinaryLCM BinaryLCM.ASL Offside
set_option maxRecDepth 65000
set_option maxHeartbeats 20000000

open Lean Elab Command WalkInputs in
run_cmd do
  let some v := (← getConstInfo ``SharedDocument.raw0).value? true | throwError "missing archive"
  let .lit (.strVal raw) := v | throwError "missing literal"
  for (span,part,rows) in [(cnpSpan,cnpRaw,cnp),(afFaultSpan,afFaultRaw,afFault)] do
    unless raw.toUTF8.extract span.1 span.2 == part.toUTF8 &&
        Stage.Syntax.archiveCharacters part == some (String.intercalate "\n" rows) do throwError "bad leaf source"
  let some body := Stage.Syntax.archiveCharacters FlagInputs.walkRaw | throwError "invalid walker"
  let rows := body.splitOn "\n"
  let stop := rows.findIdx (fun r => r.trimAscii.toString == "until blocktranslate;")
  unless rows.drop (stop+1) == post do throwError "wrong final walker block"

def path := Stage.Syntax.source ("Post()" :: WalkInputs.post) "Post()"
def code := asl_checked_code% path
theorem parsed : path = some code := by rfl

def cnpPath := Stage.Syntax.source WalkInputs.cnp "boolean HaveCommonNotPrivateTransExt()"
def cnpCode := asl_checked_code% cnpPath
theorem cnp_parsed : cnpPath = some cnpCode := by rfl

def afPath := Stage.Syntax.source WalkInputs.afFault
  "FaultRecord AArch64.AccessFlagFault(bits(52) ipaddress,boolean NS, integer level, AccType acctype, boolean iswrite, boolean secondstage, boolean s2fs1walk)"
def afCode := asl_checked_code% afPath
theorem af_parsed : afPath = some afCode := by rfl

end AslClosure.Ports.Tables.Post
