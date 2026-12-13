/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import BinaryLCM.Reference
import BinaryLCM.FactorData
import LCMSourcePV.PrimeCover.Execution
import LCMSourcePV.PrimeCover.Factors

namespace BinaryLCM
open LCMSourcePV.PrimeCover

private theorem primes_of_check {a b : ℕ} {ps : List ℕ} (hc : check a b ps = true) :
    ∀ p ∈ ps, Nat.Prime p := by
  induction ps generalizing a with
  | nil => simp
  | cons q qs ih =>
    simp only [check, Bool.and_eq_true] at hc
    intro p h
    rcases List.mem_cons.mp h with rfl | h
    · exact primeTest_sound hc.1.1
    · exact ih hc.2 p h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem skipped_checked :
    factorTraceCheck 125 89693 512 3273 reference historicalFactors = true := by
  decide +kernel

/-- Each row realizes the *maximal* allowed prime selected by the downward search. -/
theorem reference_trace : CoverTrace 125 89693 512 3273 reference :=
  trace_of_factor_checks (primes_of_check reference_checked) skipped_checked

/-- Complete selected output of the historical bounded greedy algorithm. -/
theorem greedy_output : LCMSourcePV.PrimeCover.Math.run 125 512 3273 89693 = reference :=
  trace_run reference_trace

/-- Exact source-level execution of the three numerical function bodies, independent
of the separate byte-level semantics. Fuel and memory capacity are discharged here. -/
theorem source_output : ∃ final,
    Execution.ExecSelectedSource 3273 89693 125 512 final ∧
    final.returned = some 454 ∧ Stored final reference ∧ 89693 ≤ final.a := by
  simpa only [reference_extent.1] using
    Execution.closed_source_run reference_trace (by decide) (by decide) (by decide)

end BinaryLCM
