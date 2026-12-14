import Transfer.Mathematics
import Census
import Mutation
import TotalLength

namespace RoundFourteen
open Arm64 FreshTransfer

/-- Count the chronological PC and operand effects of the original machine.
   Classify candidate tests against the word read back from their returning row. -/
structure OriginalCensus (s f : State) (tr : List Effect) : Prop where
  returned : OriginalOutput s f
  ordered : observe 0 (RoundSeven.tags tr)=schedule
  counts : tally none (observe 0 (RoundSeven.tags tr))=⟨454,91432,88107,3779,87653⟩
  divisions : (observe 0 (RoundSeven.tags tr)).length=179993
  saved : savedTests none (originalReadback f) (observe 0 (RoundSeven.tags tr))=64190
  rejected : (tally none (observe 0 (RoundSeven.tags tr))).tests -
    savedTests none (originalReadback f) (observe 0 (RoundSeven.tags tr))=27242
  receipt : ∀ item ∈ RoundSeven.receipt, item ∈ RoundSeven.index tr

theorem exact_return (p : Program) (s : State) (entry : FreshA64.Application.Entry (project s))
    (run : s.status=.Running) (grants : Grants s.mem) :
    ∃ f tr, RoundSix.First p s f tr ∧ OriginalCensus s f tr ∧
      ∀ g es, RoundSix.First p s g es → g=f ∧ es=tr := by
  obtain ⟨f,tr,one,only,log,_,_,small⟩ := first_schedule p s entry run grants
  obtain ⟨g,es,orig,out,_⟩ := RoundSix.canonical p s entry run grants
  obtain ⟨rfl,rfl⟩ := only _ _ orig
  have back : originalReadback g = FreshA64.Application.expected :=
    (readback_eq g).symm.trans out.2.2.1.buffer
  have t := tally_rows 3273 FreshA64.Application.expected none
  have kept := saved_rows 3273 FreshA64.Application.expected none
  change tally none schedule=_ at t
  change savedTests none FreshA64.Application.expected schedule=_ at kept
  have counts := (congrArg (tally none) (log 0)).trans (t.trans checked_census.1)
  have saves : savedTests none (originalReadback g) (observe 0 (RoundSeven.tags es))=64190 := by
    rw [back,log,kept,checked_census.2]
  refine ⟨g,es,orig,⟨out,log 0,counts,?_,saves,?_,small⟩,only⟩
  · rw [number_of_divisions none,counts]; decide
  · rw [counts,saves]; decide

#print axioms exact_return
end RoundFourteen
