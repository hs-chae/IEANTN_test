import OriginalClosure.VectorFetch
import OriginalClosure.WordTable

namespace OriginalClosure.Vector
open FreshFP SemanticFP

set_option maxRecDepth 131072
set_option maxHeartbeats 10000000

theorem vector_table : Scalar.bound (row FFTCore.vectorLayout.im) FFTCore.sourceTable=true := by
  apply WordTable.bound wordRow
  rw [FFTCore.checkedTable]
  decide +kernel

theorem scalar_table : Scalar.bound (row FreshFP.Scalar.layout.im) FreshFP.Scalar.ops=true := by
  apply WordTable.bound wordRow
  rw [FreshFP.Scalar.checkedTable]
  decide +kernel

theorem harness_table : Scalar.bound (row ScalarProcess.harnessLayout.im) ScalarProcess.executableHarness.val=true := by
  apply WordTable.bound wordRow
  decide +kernel

end OriginalClosure.Vector
