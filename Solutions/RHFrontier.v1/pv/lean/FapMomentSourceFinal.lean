/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FapMomentSource
import FapMomentNumerics
import ScalarHost
import FapMomentRational
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace RHFrontier.FapMomentPV
open GoldbachDirect RH080Next.ScalarHost RHFrontier.Moments

def SourceMainResult (words : List Nat) : Prop :=
  Correspondence.SourceSyntaxCorresponds source program ∧
    mainOutput program (fun f => Execution.call 10000 f []) = some words

theorem actual_main_shape (run : String → Option Nat) :
    mainOutput program run = callSequence run
      ["moment_upper_two", "moment_lower_four", "moment_abs_upper_six"] := rfl

theorem actual_main_output :
    mainOutput program (fun f => Execution.call 10000 f []) =
      some [24097054823626, 12606933720564, 10967102019662] := by
  rw [actual_main_shape]
  simp only [callSequence, actual_upper_two, actual_lower_four, actual_abs_six,
    Option.bind_some]
  rfl

theorem actual_source_main_result :
    SourceMainResult [24097054823626, 12606933720564, 10967102019662] :=
  ⟨actual_source_syntax, actual_main_output⟩

/-- Mathematical correctness for every accepted output of this fixed C main.
The source execution determines all three output words; the bounds refer to the
original locked rational Fap input, and no independent coarse cap is substituted. -/
theorem source_output_qspec (u2 l4 u6 : Nat)
    (h : SourceMainResult [u2, l4, u6]) :
    qFullMoment 2 RH080Next.FapPV.Data.affineNodes 80 ≤
        (u2 : ℚ) / 100000000000000 ∧
      (l4 : ℚ) / 100000000000000 ≤
        qFullMoment 4 RH080Next.FapPV.Data.affineNodes 80 ∧
      qAbsoluteMomentUpper 6 RH080Next.FapPV.Data.affineNodes 80 ≤
        (u6 : ℚ) / 100000000000000 := by
  have he := actual_main_output.symm.trans h.2
  simp only [Option.some.injEq, List.cons.injEq, and_true] at he
  rcases he with ⟨hu2, hl4, hu6⟩
  subst u2
  subst l4
  subst u6
  exact ⟨MomentCertificates.signed_second_source_bound,
    MomentCertificates.signed_fourth_source_bound,
    MomentCertificates.absolute_sixth_source_bound⟩

theorem source_first_rational_caps :
    qFullMoment 2 RH080Next.FapPV.Data.affineNodes 80 ≤ (241 : ℚ) / 1000 ∧
      (1 : ℚ) / 8 ≤ qFullMoment 4 RH080Next.FapPV.Data.affineNodes 80 ∧
      qAbsoluteMomentUpper 6 RH080Next.FapPV.Data.affineNodes 80 ≤ (3 : ℚ) / 25 := by
  have h := source_output_qspec _ _ _ actual_source_main_result
  exact ⟨le_trans h.1 (by norm_num),
    le_trans (by norm_num) h.2.1,
    le_trans h.2.2 (by norm_num)⟩

#print axioms actual_main_output
#print axioms actual_source_main_result
#print axioms source_output_qspec
#print axioms source_first_rational_caps
end RHFrontier.FapMomentPV
