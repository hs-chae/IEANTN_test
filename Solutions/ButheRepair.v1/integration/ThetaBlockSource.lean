/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ThetaBlockNumeric
import ButheMomentSourceAPI
import ButheLogSourceAPI

/-! Source-first prime-block and endpoint-log outputs are consumed here.
Only the final chord/tangent arithmetic and coverage assembly are kernel
postprocessing. This file does not claim that the untrusted CSV producer or
the external physical-run IO harness has been source verified. -/
namespace ButheRepair.BlockChain
open Real PackedMoments
open RHFrontier.FinitePsiPV.Model
set_option maxHeartbeats 0

def admissible (a b k m L U L' U' : ℕ) : Bool :=
  decide (2 ≤ a ∧ a < b ∧ b-a ≤ 1024 ∧ b ≤ 10000000 ∧ m < packingUnit) &&
    numeric a b k m (logLower a) (logLower b) L U L' U'

theorem source_step {a b k m L U L' U' : ℕ}
    (good : admissible a b k m L U L' U' = true)
    (numerical : packedSummary (a+1) (b-a) = k*packingUnit+m) :
    Segment a b L U L' U' := by
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq] at good
  obtain ⟨⟨ha,hab,hlen,hb,hm⟩,checked⟩ := good
  have momentSource := MomentPV.Execution.source_moments
    (by omega : 2 ≤ a+1) (by omega : 1 ≤ b-a) hlen
    (by omega : a+1+(b-a) ≤ 10000001) hm numerical
  have logA := LogPV.SourceAPI.source_log_word_of_eq a (logLower a) ha
    (by omega) rfl
  have logB := LogPV.SourceAPI.source_log_word_of_eq b (logLower b)
    (by omega) hb rfl
  apply checked_step (by omega : 0 < a) hab momentSource.countCorrect
    momentSource.momentCorrect logA.lower logB.lower _ checked
  simpa only [Nat.cast_add, Nat.cast_ofNat] using logA.upper

#print axioms source_step
end ButheRepair.BlockChain
