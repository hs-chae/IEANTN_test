/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheMomentSource
import ButheMomentCorrect
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ButheRepair.MomentPV.Execution
open GoldbachDirect
open ButheRepair.PackedMoments

/-- Two successful executions of the original deterministic fuel model agree.
This uses proved fuel monotonicity, rather than assuming termination or an output. -/
theorem call_unique {first second : Nat} {name : String} {inputs : List Nat}
    {left right : Nat} (one : call first name inputs = some left)
    (two : call second name inputs = some right) : left=right := by
  have one' := call_mono (Nat.le_max_left first second) name inputs left one
  have two' := call_mono (Nat.le_max_right first second) name inputs right two
  exact Option.some.inj (one'.symm.trans two')

/-- Every successful actual source-model call has the proved mathematical output. -/
theorem moment_execution_correct {lo len fuel output : Nat} (loLower : 2 ≤ lo)
    (lenLower : 1 ≤ len) (lenUpper : len ≤ 1024) (rangeUpper : lo+len ≤ 10000001)
    (run : call fuel "prime_block_moment" [lo,len] = some output) :
    output = trueCount lo len * packingUnit + trueMoment lo len := by
  obtain ⟨canonicalFuel,canonical⟩ := derivation_adequate
    (moment_call lo len loLower lenLower lenUpper rangeUpper)
  exact call_unique run canonical

/-- The independent parser relation and source execution are retained with every
count/first-moment record. The numerical packed proof is kernel-only evidence;
source-first PV additionally requires the actual C correctness/adequacy chain. -/
structure SourceMoments (lo len count moment : Nat) : Prop where
  sourceSyntax : Correspondence.SourceSyntaxCorresponds ButheRepair.MomentPV.source
    ButheRepair.MomentPV.program
  sourceDerivation : Derivation (.function "prime_block_moment" [lo,len]
    (count*packingUnit+moment))
  sourceExecution : ∃ fuel, call fuel "prime_block_moment" [lo,len] =
    some (count*packingUnit+moment)
  countCorrect : trueCount lo len = count
  momentCorrect : trueMoment lo len = moment

/-- A numerical record is accepted only after source correctness and exact original
interpreter execution have been joined to the independently kernel-checked bank. -/
theorem source_moments {lo len count moment : Nat} (loLower : 2 ≤ lo)
    (lenLower : 1 ≤ len) (lenUpper : len ≤ 1024) (rangeUpper : lo+len ≤ 10000001)
    (momentBound : moment < packingUnit)
    (numerical : packedSummary lo len = count*packingUnit+moment) :
    SourceMoments lo len count moment := by
  have canonical : trueCount lo len * packingUnit + trueMoment lo len =
      count*packingUnit+moment :=
    (packedSummary_count_moment lo len loLower).symm.trans numerical
  have sourceDerivation : Derivation (.function "prime_block_moment" [lo,len]
      (count*packingUnit+moment)) := by
    rw [←canonical]
    exact moment_call lo len loLower lenLower lenUpper rangeUpper
  obtain ⟨fuel,execution⟩ := derivation_adequate sourceDerivation
  change call fuel "prime_block_moment" [lo,len] = some (count*packingUnit+moment) at execution
  have sourceCorrect := moment_execution_correct loLower lenLower lenUpper rangeUpper execution
  have trueMomentBound := trueMoment_lt_packingUnit lo len rangeUpper lenUpper
  have countCorrect := congrArg (fun n : Nat => n/packingUnit) sourceCorrect
  rw [packing_div _ _ momentBound,packing_div _ _ trueMomentBound] at countCorrect
  have momentCorrect := congrArg (fun n : Nat => n%packingUnit) sourceCorrect
  rw [packing_mod _ _ momentBound,packing_mod _ _ trueMomentBound] at momentCorrect
  exact ⟨ButheRepair.MomentPV.actual_source_syntax,sourceDerivation,
    ⟨fuel,execution⟩,countCorrect.symm,momentCorrect.symm⟩

#print axioms moment_execution_correct
#print axioms source_moments
end ButheRepair.MomentPV.Execution
