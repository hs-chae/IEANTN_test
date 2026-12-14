import AslClosure.StagePrivilege

namespace AslClosure.Ports.Stage.Permission
open BinaryLCM.ASL Offside BinaryLCM.Reference
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000

def cached := asl_checked_code% Syntax.permissionPath
theorem parsed : Syntax.permissionPath = some cached := by rfl

end AslClosure.Ports.Stage.Permission
