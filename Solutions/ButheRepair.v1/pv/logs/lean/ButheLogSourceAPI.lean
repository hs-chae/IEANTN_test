/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheLogBinary
import ButheLogSource
import ScalarHost
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ButheRepair.LogPV.Execution
open GoldbachDirect RHFrontier.FinitePsiPV.Model

theorem function_safe {name : String} {values : List Nat} {value : Nat}
    (proof : Derivation (.function name values value)) : checked value = some value :=
  match proof with
  | .function _ _ _ _ _ safe => safe

theorem endpoint_call (n : Nat) (hn : 2 ≤ n) (hN : n ≤ 10000000) :
    Derivation (.function "endpoint_log_lower" [n] (logLower n)) := by
  apply Derivation.function (f := ButheRepair.LogPV.endpoint_log_lower_ast)
  · rfl
  · rfl
  · rfl
  · rfl
  · change Derivation (.statement [("n",n)] (.block _) (.returned _))
    apply Derivation.block (result := .returned _)
    apply Derivation.seqNext (next := [("n",n)])
    · apply Derivation.ifZero
      apply Derivation.binary (a := n) (b := 2)
      · exact .variable (by simp [lookup])
      · exact literal_run _ 2 _ (small_word (by decide))
      · simp only [binary,if_neg (by omega : ¬n<2)]
    · apply Derivation.seqNext (next := [("n",n)])
      · apply Derivation.ifZero
        apply Derivation.binary (a := n) (b := 10000000)
        · exact .variable (by simp [lookup])
        · exact literal_run _ 10000000 _ (small_word (by decide))
        · simp only [binary,if_neg (by omega : ¬10000000<n)]
      · apply Derivation.seqReturn
        apply Derivation.returnValue
        exact .exprCall (.argsCons (.variable (by simp [lookup])) .argsNil) (log_call n hn hN)
  · exact function_safe (log_call n hn hN)

theorem example_call :
    Derivation (.function "endpoint_log_example" [] (logLower 10000000)) := by
  apply Derivation.function (f := ButheRepair.LogPV.endpoint_log_example_ast)
  · rfl
  · rfl
  · rfl
  · rfl
  · change Derivation (.statement [] (.block _) (.returned _))
    apply Derivation.block (result := .returned _)
    apply Derivation.seqReturn
    apply Derivation.returnValue
    exact .exprCall (.argsCons
      (literal_run _ 10000000 _ (small_word (by decide))) .argsNil)
      (endpoint_call 10000000 (by decide) (by decide))
  · exact function_safe (endpoint_call 10000000 (by decide) (by decide))
end ButheRepair.LogPV.Execution

namespace ButheRepair.LogPV.SourceAPI
open RHFrontier.FinitePsiPV.Model

def SourceMainAccepted : Prop :=
  GoldbachDirect.Correspondence.SourceSyntaxCorresponds source program ∧
    ∃ fuel, RH080Next.ScalarHost.mainOutput program (fun name => Execution.call fuel name []) =
      some [logLower 10000000]

theorem source_main : SourceMainAccepted := by
  obtain ⟨fuel,run⟩ := Execution.derivation_adequate Execution.example_call
  change Execution.call fuel "endpoint_log_example" [] = some (logLower 10000000) at run
  refine ⟨actual_source_syntax,fuel,?_⟩
  have shape (run : String → Option Nat) :
      RH080Next.ScalarHost.mainOutput program run =
        RH080Next.ScalarHost.callSequence run ["endpoint_log_example"] := rfl
  rw [shape]
  simp only [RH080Next.ScalarHost.callSequence,run,Option.bind_eq_bind,Option.bind_some,pure]

/-- A source-linked word for the actual endpoint C function, including its enclosures. -/
structure SourceLogWord (n word : Nat) : Prop where
  sourceSyntax : GoldbachDirect.Correspondence.SourceSyntaxCorresponds source program
  sourceMain : SourceMainAccepted
  sourceExecution : ∃ fuel, Execution.call fuel "endpoint_log_lower" [n] = some word
  lower : (word : Real)/1000000000 ≤ Real.log (n : Real)
  upper : Real.log (n : Real) ≤ ((word : Real)+1536)/1000000000

theorem source_log_word (n : Nat) (hn : 2≤n) (hN : n≤10000000) :
    SourceLogWord n (logLower n) :=
  { sourceSyntax := actual_source_syntax
    sourceMain := source_main
    sourceExecution := Execution.derivation_adequate (Execution.endpoint_call n hn hN)
    lower := (ButheRepair.LogPV.Math.logLower_spec_1e7 n hn hN).1
    upper := (ButheRepair.LogPV.Math.logLower_spec_1e7 n hn hN).2 }

theorem source_log_word_of_eq (n word : Nat) (hn : 2≤n) (hN : n≤10000000)
    (hword : logLower n = word) : SourceLogWord n word :=
  hword ▸ source_log_word n hn hN

#print axioms source_main
#print axioms source_log_word
#print axioms source_log_word_of_eq
end ButheRepair.LogPV.SourceAPI
