import AslClosure.StageSyntax
import AslClosure.StageBranch
import ASL.PlatformTranslation

namespace AslClosure.Ports.Stage.Tail
open BinaryLCM.ASL Offside BinaryLCM.Reference

set_option maxRecDepth 60000
set_option maxHeartbeats 18000000

/-- Begin directly after the whole enabled/disabled translation branch. The
preceding assignments and the branch guard delimit this point in the source AST. -/
def suffix : Code → Option Code
  | .seq (.branch _ _ _) (.seq (.atom ["ipaddress","=","bits","(","52",")","UNKNOWN"])
      (.seq (.atom ["secondstage","=","FALSE"]) (.seq (.atom ["s2fs1walk","=","FALSE"])
        (.seq (.branch ["s1_enabled"] _ _) tail)))) => some tail
  | _ => none

def path : Option Code := Syntax.firstPath >>= suffix
def cached := asl_checked_code% path
theorem parsed : path = some cached := by rfl

end AslClosure.Ports.Stage.Tail
