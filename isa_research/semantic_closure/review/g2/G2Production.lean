import G2Count
import G2Application
import OriginalClosure.ValueAudit

namespace G2Review
open BinaryLCM BinaryLCM.Reference LCMClosure

/-- The independently reviewed repair is the function used by the production
    historical-bound entry, on all source states. -/
theorem production_eq : UnsignedDivision.tick = divisionTick := rfl

theorem production_old_witness (a : Reference.State) :
    UnsignedDivision.tick (high a) = none ∧ (UnsignedDivision.legacyTick (high a)).isSome = true := by
  obtain ⟨old,corrected,_⟩ := high_control a
  exact ⟨production_eq ▸ corrected,by rw [old]; rfl⟩

theorem production_count (a : Reference.State) (n m d : BitVec 5) :
    Nat.card {j : Fin (2^62) //
      let v := install a (address j) (UnsignedDivision.word n m d)
      UnsignedDivision.tick v ≠ UnsignedDivision.legacyTick v} = 4611615649683210240 :=
  realized_count a n m d

end G2Review

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let root := `LCMClosure.UnsignedDivision.quantitative
  OriginalClosure.ValueAudit.requirePaths root [`LCMClosure.UnsignedDivision.buffer,`LCMClosure.UnsignedDivision.edge,
    `AslClosure.memoryFetch_original,`BinaryLCM.ASL.Platform.fetch_eq,`BinaryLCM.ASL.Platform.sitePlatform,
    `LCMClosure.UnsignedDivision.real_step,`LCMClosure.follow_edges,`LCMClosure.certify_buffer,
    `LCMClosure.quantitative_from_result]
    [`LCMClosure.UnsignedDivision.legacyTick,`G2Review.historical,`LCMClosure.quantitative]
  let axs ← collectAxioms root
  unless axs.all ([`propext,`Classical.choice,`Quot.sound].contains ·) do
    throwError "unexpected axioms for {root}: {axs}"
  logInfo m!"AXIOMS {root} {axs}"
