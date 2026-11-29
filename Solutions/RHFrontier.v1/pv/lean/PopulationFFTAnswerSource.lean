/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import PopulationFFTAnswerTransport
set_option autoImplicit false
set_option maxHeartbeats 0
namespace RHFrontier.PopulationFFT.AnswerSourceBridge
open GoldbachDirect GoldbachDirect.Semantics RH080Next.FFTPV
open RH080Next.FFTPV.AnswerSource WordArrays SourceLocals SourceScalarSlots SourceBindings
open ApplicationBirthFrame

def profileProgram (fap : Bool) : Program:=if fap then RHFrontier.PopulationFFT3RecursivePV.program else RHFrontier.W4Convert3RecursivePV.program
def profileBody (fap : Bool) : Stmt:=if fap then RHFrontier.PopulationFFT3RecursivePV.population_recursive_norm_upper_ast.body else RHFrontier.W4Convert3RecursivePV.w4_recursive_norm_upper_ast.body
def profileAllowance : Bool → Nat := RHFrontier.PopulationFFT.Postprocess.profileAllowance

theorem actual_profile_answer (fap : Bool) :
    ((ProductRow.items (profileBody fap)).drop 39).take 2=[answerDeclaration,statusBranch (profileAllowance fap)] := by
  cases fap <;> rfl

theorem source_answer_total {F : Type} (context : Context F) (fap : Bool)
    (programPinned : context.program=profileProgram fap)
    (before : State F) (workObject : Nat) (ids : InputVar→Nat) (data : Nat→Nat)
    (well : WellScoped before)
    (params : Locals before (fun v=>name (inputLift v)) (fun v=>type (inputLift v)) ids before.scope
      (fun v=>values workObject 0 0 0 (inputLift v)))
    (array : WordArrayRep before workObject 512 data) (separate : ∀v,workObject≠ids v)
    (totalDigits : ∀k,k<6 → data (192+k)<1000000000) (quadDigits : ∀k,k<6 → data (208+k)<1000000000)
    :
    Correspondence.SourceSyntaxCorresponds RHFrontier.W4Convert3RecursivePV.source RHFrontier.W4Convert3RecursivePV.program ∧
      Correspondence.SourceSyntaxCorresponds RHFrontier.PopulationFFT3RecursivePV.source RHFrontier.PopulationFFT3RecursivePV.program ∧
      ((ProductRow.items (profileBody fap)).drop 39).take 2=[answerDeclaration,statusBranch (profileAllowance fap)] ∧
      (∃after answerId,ExecList context before [answerDeclaration,statusBranch (profileAllowance fap)] .normal after ∧
      Slot after answerId before.scope .u64 (.integer (integer64 (RHFrontier.PopulationFFT.Postprocess.answerResult data (profileAllowance fap)))) ∧
      after.environment.lookup "answer"=some (scalarPointer answerId .u64) ∧
      after.scope=before.scope ∧ WordArrayRep after workObject 512 data ∧
      Frame before.nextObject before after [] ∧
      RHFrontier.PopulationFFT.Postprocess.answerResult data (profileAllowance fap)<2^64 ∧
      (∀other flow,ExecList context before [answerDeclaration,statusBranch (profileAllowance fap)] flow other → flow=.normal ∧ other=after)) := by
  have selected : findFunction context.program "convert_bound"=some RHFrontier.PopulationFFT3RecursivePV.convert_bound_ast:=by
    rw [programPinned]
    cases fap <;> rfl
  have budget : profileAllowance fap≤615:=by exact of_decide_eq_true rfl
  exact ⟨RHFrontier.W4Convert3RecursivePV.actual_source_syntax,RHFrontier.PopulationFFT3RecursivePV.actual_source_syntax,actual_profile_answer fap,
    RHFrontier.PopulationFFT.Answer.RH080Next.FFTPV.AnswerSource.answer_total context selected before workObject (profileAllowance fap) ids data well params array separate totalDigits quadDigits budget⟩

#print axioms actual_profile_answer
#print axioms source_answer_total
end RHFrontier.PopulationFFT.AnswerSourceBridge
