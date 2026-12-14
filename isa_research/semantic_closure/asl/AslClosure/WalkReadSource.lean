import AslClosure.WalkRegime
import AslClosure.FlagInputs

namespace AslClosure.Ports.Tables.Read
open BinaryLCM.ASL Offside
set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

open Lean Elab Command WalkInputs in
run_cmd do
  let some v := (← getConstInfo ``SharedDocument.raw0).value? true | throwError "missing archive"
  let .lit (.strVal raw) := v | throwError "missing archive literal"
  for (span,part,rows) in [(ptwSpan,ptwRaw,ptw),(mpamSpan,mpamRaw,mpam),(defMpamSpan,defMpamRaw,defMpam),
      (haveMpamSpan,haveMpamRaw,haveMpam),(haveEMpamSpan,haveEMpamRaw,haveEMpam)] do
    unless raw.toUTF8.extract span.1 span.2 == part.toUTF8 && Stage.Syntax.archiveCharacters part ==
        some (String.intercalate "\n" rows) do throwError "incorrect physical table access source at {span.1}"
  for c in ["constant PARTIDtype DefaultPARTID = 0","constant PMGtype DefaultPMG = 0"] do
    unless defMpamRaw.contains ("hover=\"" ++ c ++ "\"") do throwError "wrong initial MPAM constant"
  let some body := Stage.Syntax.archiveCharacters FlagInputs.walkRaw | throwError "invalid table walk"
  let rows := body.splitOn "\n"
  let start := rows.findIdx (fun r => r.trimAscii.toString == "repeat")
  let stop := rows.findIdx (fun r => r.trimAscii.toString == "until blocktranslate;")
  unless (rows.drop (start+1)).take (stop-start-1) == loopBody do throwError "table loop body differs"

inductive Proc | ptw | current | defaults | baseExt | enhanced | step deriving DecidableEq

def path : Proc → Option Code
  | .ptw => Stage.Syntax.source WalkInputs.ptw
    "AccessDescriptor CreateAccessDescriptorPTW(AccType acctype, boolean secondstage, boolean s2fs1walk, integer level)"
  | .current => Stage.Syntax.source WalkInputs.mpam "MPAMinfo GenMPAMcurEL(boolean InD)"
  | .defaults => Stage.Syntax.source WalkInputs.defMpam "MPAMinfo DefaultMPAMinfo(boolean secure)"
  | .baseExt => Stage.Syntax.source WalkInputs.haveMpam "boolean HaveMPAMExt()"
  | .enhanced => Stage.Syntax.source WalkInputs.haveEMpam "boolean HaveEMPAMExt()"
  | .step => Stage.Syntax.source ("Step()" :: WalkInputs.loopBody) "Step()"

private def ptw := asl_checked_code% (path .ptw)
private def current := asl_checked_code% (path .current)
private def defaults := asl_checked_code% (path .defaults)
private def baseExt := asl_checked_code% (path .baseExt)
private def enhanced := asl_checked_code% (path .enhanced)
private def step := asl_checked_code% (path .step)

def code : Proc → Code
  | .ptw => ptw | .current => current | .defaults => defaults
  | .baseExt => baseExt | .enhanced => enhanced | .step => step

theorem parsed (p : Proc) : path p = some (code p) := by cases p <;> rfl

end AslClosure.Ports.Tables.Read
