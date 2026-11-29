/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier source-first numerical team
-/
import FFTMainSourceNormCall
import FFTMainIOContract
import FFTFapSourceCertificate
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace RHFrontier.FapSourceBuffer
open RH080Next RH080Next.FFTPV
open GoldbachDirect GoldbachDirect.Semantics WordArrays
open MainAllocation MainSuffix MainCertificate MainRootBirth SourceLocals

def initial : State MainIO.IOState :=
  {environment:=[],objects:=fun _=>none,nextObject:=0,scope:=0,nextScope:=1,mode:=.host,foreign:={}}

theorem initial_well : WellScoped initial := by
  refine ⟨by change 0<1;decide,?_,?_⟩
  · intro id object present;cases present
  · intro id object scope present storage;cases present

def sourcePrefix : List Stmt :=
  (bodyItems FapFFTRecursivePV.fap_recursive_norm_upper_ast).take 23

theorem sourcePrefix_shape : sourcePrefix = allocationPrefix ++
    (guardPrefix ++ (frontStatements .fap ++ [MainRecursiveStatement.statement])) := by rfl

/-- A live internal source buffer, after the actual parameter birth, allocations,
NULL checks, input loading and FFT statement. It is not freed final storage and
contains no successful-effects or prepared-application-state assumption. -/
def LiveBuffer (outputData : Nat → Nat) : Prop :=
  Correspondence.SourceSyntaxCorresponds InputLoader.Profile.fap.source InputLoader.Profile.fap.program ∧
  ∃ (entered loaded transformed : State MainIO.IOState) (objects ids : Role → Nat)
      (pointerBase status jId : Nat) (tableData oldWork workData : Nat → Nat),
    bindParameters {initial.enterScope with environment:=[]}
      FapFFTRecursivePV.fap_recursive_norm_upper_ast.parameters
      [.integer (integer64 InputLoader.Profile.fap.grid)] = some entered ∧
    ExecList (MainIO.memoryOnlyContext InputLoader.Profile.fap.program)
      entered sourcePrefix .normal transformed ∧
    MainRecursiveStatement.Ready loaded transformed .fap fapCertificate
      initial.nextObject initial.nextScope pointerBase status jId objects ids
      tableData oldWork outputData workData

theorem actual_live_buffer : ∃outputData, LiveBuffer outputData := by
  let context := MainIO.memoryOnlyContext InputLoader.Profile.fap.program
  have small : InputLoader.Profile.fap.grid ≤ 2^24 := by decide
  obtain ⟨entered,parameters,lookup,slot,we,enteredScope,mode,_,_,_⟩ :=
    bind_norm_parameter InputLoader.Profile.fap.grid initial_well (by have h:=small;omega)
  obtain ⟨allocated,objects,ids,allocRun,raw,_,_⟩ :=
    four_allocations context lookup slot we (mode.trans (by rfl)) enteredScope small
      (calloc_absent context .fap rfl) (MainIO.memoryOnly_hasMemory _)
  have guards := raw.initialized.all_guard_steps context
  obtain ⟨loaded,pointerBase,status,jId,tableData,oldWork,frontRun,front⟩ :=
    raw_to_loaded context .fap rfl raw
  obtain ⟨transformed,outputData,workData,recursiveRun,recursive⟩ :=
    MainRecursiveStatement.execute context .fap rfl fapCertificate front
  refine ⟨outputData,InputLoader.Profile.actual_syntax .fap,
    entered,loaded,transformed,objects,ids,pointerBase,status,jId,
    tableData,oldWork,workData,parameters,?_,recursive⟩
  rw [sourcePrefix_shape]
  exact MainFinish.append_run allocRun (MainFinish.append_run guards.execution
    (frontRun.append recursiveRun).execution)

/-- The full signed complex integer buffer agrees with the independently proved
FFT trace. This refers to live storage at statement23, before release. -/
theorem LiveBuffer.cells_eq {outputData : Nat → Nat} (actual : LiveBuffer outputData) :
    RecursiveSource.cells outputData 0 131072 = FapForest17.output := by
  obtain ⟨_,entered,loaded,transformed,objects,ids,pointerBase,status,jId,
    tableData,oldWork,workData,_,_,ready⟩ := actual
  exact ready.cells

theorem LiveBuffer.real_projection {outputData : Nat → Nat} (actual : LiveBuffer outputData)
    (k : Nat) (hk : k < 131072) :
    (ComplexSource.pair outputData (k*12)).1 = (FapForest17.output.getD k (0,0)).1 := by
  obtain ⟨_,entered,loaded,transformed,objects,ids,pointerBase,status,jId,
    tableData,oldWork,workData,_,_,ready⟩ := actual
  exact ready.outputValues k hk

def realProjection (outputData : Nat → Nat) (indices : List Nat) : List Int :=
  indices.map (fun k => (ComplexSource.pair outputData (k*12)).1)

def kernelProjection (indices : List Nat) : List Int :=
  indices.map (fun k => (FapForest17.output.getD k (0,0)).1)

def SourceProjection (indices : List Nat) (values : List Int) : Prop :=
  ∃outputData, LiveBuffer outputData ∧ values = realProjection outputData indices

theorem source_projection_value {indices : List Nat} {values : List Int}
    (actual : SourceProjection indices values)
    (inside : ∀k ∈ indices, k < 131072) : values = kernelProjection indices := by
  obtain ⟨outputData,live,rfl⟩ := actual
  apply List.map_congr_left
  intro k hk
  exact live.real_projection k (inside k hk)

/-- This source-linked provider leaves finite projection inequalities to an
honestly labelled kernel postprocessor. No C projection-checker is asserted. -/
theorem actual_source_projection (indices : List Nat)
    (inside : ∀k ∈ indices, k < 131072) :
    SourceProjection indices (kernelProjection indices) := by
  obtain ⟨outputData,live⟩ := actual_live_buffer
  refine ⟨outputData,live,?_⟩
  exact (source_projection_value ⟨outputData,live,rfl⟩ inside).symm

theorem projection_property {indices : List Nat} {values : List Int}
    (actual : SourceProjection indices values) (inside : ∀k ∈ indices, k < 131072)
    (P : List Int → Prop) (proved : P (kernelProjection indices)) : P values := by
  rw [source_projection_value actual inside]
  exact proved

#print axioms initial_well
#print axioms actual_live_buffer
#print axioms LiveBuffer.cells_eq
#print axioms LiveBuffer.real_projection
#print axioms source_projection_value
#print axioms actual_source_projection
#print axioms projection_property
end RHFrontier.FapSourceBuffer
