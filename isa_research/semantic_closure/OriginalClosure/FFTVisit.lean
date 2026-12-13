import OriginalClosure.FFTApplication
import Lean

namespace OriginalClosure.FFTApplication
open FreshFP FreshFP.FFTCore SemanticFP
open OriginalClosure.FFTMask
open Lean Meta Elab Tactic
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private theorem concatChunk {n m : Nat} {a b c : S} (ab : trace fftOps n a = some b)
    (bc : trace fftOps m b = some c) : trace fftOps (n+m) a = some c :=
  appendTraceIn vectorLayout fftOps n m a b c ab bc

/-- Reuse the immutable checked chunks that construct the predecessor's
    4,959-step proof, stopping at its last 15-instruction block. The
    elaborator assembles proof applications only; their types determine the
    entry, byte image, length and full successor at every join. -/
theorem prefix4944 : trace sourceTable 4944 concreteEntry = some c17_206 := by
  rw [checkedTable]
  run_tac
    let original := `FreshFP.FFTComplete
    let batches := (List.range 17).map fun k =>
      mkPrivateNameCore original (.str `FreshFP.FFTCore ("batch" ++ toString k))
    let mut proof := mkConst `FreshFP.FFTCore.h17_205
    for chunk in (batches ++ [`FreshFP.FFTCore.h17_204]).reverse do
      proof ← mkAppM ``concatChunk #[mkConst chunk,proof]
    closeMainGoalUsing `prefix4944 fun _ _ => pure proof

def guardEntry : S := (trace fftOps 11 c17_206).getD c17_206

private theorem visit11 : trace fftOps 11 c17_206 = some guardEntry := by rfl
theorem at_guard : guardEntry.pc = site ∧ 21 < guardEntry.x.size ∧
    xr guardEntry 21 = maxFinite := by decide +kernel

theorem reaches_guard (seed : Arm64.CpuState Unit Unit) :
    Path (mixedStep seed) (FFT.valid vectorLayout sourceTable) 4955 concreteEntry guardEntry := by
  have tail : trace sourceTable 11 c17_206 = some guardEntry := checkedTable ▸ visit11
  exact (paths seed).mpr (FFT.path_of_trace (appendTraceIn vectorLayout sourceTable 4944 11 _ _ _
    prefix4944 tail))

end OriginalClosure.FFTApplication
