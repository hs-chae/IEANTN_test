import AslClosure.EndianCore
import AslClosure.PortInputs

namespace AslClosure.Ports
open BinaryLCM.ASL
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

def ctlText : {s : String // XML.sharedBody SharedDocument.tree0
    "aarch64/functions/sysregisters/SCTLR" = some s} := ⟨Input.control,by rfl⟩
def regimeText : {s : String // XML.sharedBody SharedDocument.tree0
    "shared/translation/translation/S1TranslationRegime" = some s} :=
  ⟨Input.regime,by rfl⟩
end AslClosure.Ports
