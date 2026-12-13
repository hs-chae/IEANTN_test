import AslClosure.Condition

namespace AslClosure.Legacy.Endian
open BinaryLCM.ASL
set_option maxRecDepth 40000
set_option maxHeartbeats 10000000

def elSource : {s : String // XML.sharedBody SharedDocument.tree0 "shared/functions/system/EL0" = some s} :=
  ⟨Input.levels,by rfl⟩

end AslClosure.Legacy.Endian
