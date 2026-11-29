/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import PopulationConvert3SourceBase

set_option autoImplicit false
set_option maxHeartbeats 0
namespace RHFrontier.PopulationFFT.Source3
open GoldbachDirect GoldbachDirect.Semantics RH080Next RH080Next.FFTPV WordArrays
open SourceLocals SourceScalarSlots SourceBindings
open RH080Next.FFTPV.ConvertBoundSource

theorem tail_execution {F : Type} (context : Context F) {before : State F}
    {object size start owner i : ℕ} {ids : Var → ℕ} {data : ℕ → ℕ}
    (h : View before object size start ids owner data i) :
    ∃ after, ExecList context before tailStatements
      (.returned (.integer (integer64
        (Convert3.convert (data start) (data (start+1)) (data (start+2)))))) after := by
  have ha : data start < Convert3.base := by
    simpa [Convert3.base, base] using h.digits 0 (by norm_num)
  have hb : data (start+1) < Convert3.base := by
    simpa [Convert3.base, base] using h.digits 1 (by norm_num)
  have pass0 : Exec context before guard0 .normal before :=
    .ifFalse (index_ge_eval context h 0 (by norm_num) base (by norm_num [base])) (by
      have hd := h.digits 0 (by norm_num)
      simp only [Nat.add_zero] at hd
      simp [Value.truth, Integer.truth, Integer.boolean, Integer.toInt, IntKind.signed,
        Nat.not_le.mpr hd])
  have pass1 : Exec context before guard1 .normal before :=
    .ifFalse (index_ge_eval context h 1 (by norm_num) base (by norm_num [base])) (by
      have hd := h.digits 1 (by norm_num)
      simp [Value.truth, Integer.truth, Integer.boolean, Integer.toInt, IntKind.signed,
        Nat.not_le.mpr hd])
  by_cases hc : data (start+2) ≤ 18
  · have pass2 : Exec context before guard2 .normal before :=
      .ifFalse (index_gt_eval context h 2 (by norm_num) 18 (by norm_num)) (by
        simp [Value.truth, Integer.truth, Integer.boolean, Integer.toInt, IntKind.signed,
          Nat.not_lt.mpr hc])
    let H : ℕ := base^2 * data (start+2)
    let L : ℕ := lower data start
    have hHfit : H < 2^64 := by dsimp [H]; norm_num [base]; omega
    have hLfit : L < 2^64 := (lower_lt h.digits).trans (by norm_num [base])
    have hHs : Storable .u64 (.integer (integer64 H)) := ZeroFrame.u64_storable H hHfit
    obtain ⟨sh, dh⟩ := ZeroFrame.declare_exists h.well .u64 "high" _ hHs
    have hd := declare_storable hHs hHs.converted dh
    have vh := view_declare_extra h dh hd (by intro v; cases v <;> decide)
    have declaredH : Exec context before highDecl .normal sh :=
      .declareSome (high_eval context h hc) dh
    have hLs : Storable .u64 (.integer (integer64 L)) := ZeroFrame.u64_storable L hLfit
    obtain ⟨sl, dl⟩ := ZeroFrame.declare_exists vh.well .u64 "low" _ hLs
    have ld := declare_storable hLs hLs.converted dl
    have vl := view_declare_extra vh dl ld (by intro v; cases v <;> decide)
    have declaredL : Exec context sh lowDecl .normal sl :=
      .declareSome (lower_eval context vh) dl
    have lookupH : sl.environment.lookup "high" =
        some (scalarPointer before.nextObject .u64) := by
      rw [ld.environment, hd.environment]
      simp [List.lookup]
    have lookupL : sl.environment.lookup "low" =
        some (scalarPointer sh.nextObject .u64) := by
      rw [ld.environment]
      simp [List.lookup]
    have slotH := slot_declare_other hd.slot ld (by have hh := hd.nextObject; omega)
    have loadH := slotH.read
    have loadL := ld.slot.read
    have hHsent : H ≤ sentinel := by norm_num [sentinel] at *; omega
    have overEval := overflow_eval context sl H L _ _ lookupH lookupL loadH loadL hHsent hLfit
    have hconvert : Convert3.convert (data start) (data (start+1)) (data (start+2)) =
        if sentinel-H < L then sentinel else H+L := by
      unfold Convert3.convert
      rw [if_neg (Nat.not_le.mpr ha), if_neg (Nat.not_le.mpr hb), if_neg (by omega)]
      rfl
    by_cases hOverflow : sentinel-H < L
    · obtain ⟨after, returned, post⟩ := sentinel_block context vl
      have branchRun : Exec context sl overflowGuard
          (.returned (.integer (integer64 sentinel))) after :=
        .ifTrue overEval (by
          simp [Value.truth, Integer.truth, Integer.boolean, Integer.toInt, IntKind.signed, hOverflow]) returned
      refine ⟨after, ?_⟩
      rw [hconvert, if_pos hOverflow]
      exact .cons pass0 (.cons pass1 (.cons pass2 (.cons declaredH (.cons declaredL
        (.abrupt branchRun (by simp))))))
    · have passOverflow : Exec context sl overflowGuard .normal sl :=
        .ifFalse overEval (by
          simp [Value.truth, Integer.truth, Integer.boolean, Integer.toInt, IntKind.signed, hOverflow])
      have safe : H+L < 2^64 := by norm_num [sentinel] at *; omega
      have valueEval := packed_eval context sl H L _ _ lookupH lookupL loadH loadL safe
      refine ⟨sl, ?_⟩
      rw [hconvert, if_neg hOverflow]
      exact .cons pass0 (.cons pass1 (.cons pass2 (.cons declaredH (.cons declaredL
        (.cons passOverflow (.abrupt (.returnSome valueEval) (by simp)))))))
  · have hcgt : 18 < data (start+2) := Nat.lt_of_not_ge hc
    obtain ⟨after, returned, post⟩ := sentinel_block context h
    have branchRun : Exec context before guard2
        (.returned (.integer (integer64 sentinel))) after :=
      .ifTrue (index_gt_eval context h 2 (by norm_num) 18 (by norm_num)) (by
        simp [Value.truth, Integer.truth, Integer.boolean, Integer.toInt, IntKind.signed, hcgt]) returned
    have hconvert : Convert3.convert (data start) (data (start+1)) (data (start+2)) = sentinel := by
      unfold Convert3.convert
      rw [if_neg (Nat.not_le.mpr ha), if_neg (Nat.not_le.mpr hb), if_pos hcgt]
      rfl
    refine ⟨after, ?_⟩
    rw [hconvert]
    exact .cons pass0 (.cons pass1 (.abrupt branchRun (by simp)))

theorem only_statements : ∀ stmt ∈ statements, SourceLocalOnly.Only stmt := by
  simp [statements, tailStatements, guardN, declaration3, loop, loopBody, branch,
    condition, test, advance, returnSentinel, guard0, guard1, guard2, highDecl,
    highExpr, lowDecl, lowerExpression, returnLower, overflowGuard, overflowExpr,
    returnPacked, packedExpr, lit, SourceLocalOnly.Only, SourcePure.CallFree]

theorem convert_bound_call {F : Type} (context : Context F)
    (selected : findFunction context.program "convert_bound" =
      some PopulationFFT3RecursivePV.convert_bound_ast)
    (before : State F) (object size start : ℕ) (data : ℕ → ℕ)
    (well : WellScoped before) (array : WordArrayRep before object size data)
    (bound : start+6 ≤ size) (digits : ∀ k, k < 6 → data (start+k) < base) :
    ∃ after, Call context "convert_bound"
      [.pointer (wordPointer object start), .integer (integer64 6)] before
      (.value (.integer (integer64 (result data start)))) after ∧
        WordArrayRep after object size data ∧ MultiplyCall.CallerFrame before after [] := by
  let entry : State F := {before.enterScope with environment := []}
  have we : WellScoped entry := wellScoped_environment (wellScoped_enter well) []
  obtain ⟨sa,sn,si,da,dn,di,view⟩ := initialize_parameters3 we rfl array bound digits
  have dnMeta := declare_storable (ZeroFrame.u64_storable 6 (by norm_num))
    (ZeroFrame.u64_storable 6 (by norm_num)).converted dn
  have nlookup : sn.environment.lookup "n" = some (scalarPointer sa.nextObject .u64) := by
    rw [dnMeta.environment]
    simp [List.lookup]
  have guardEval : Eval context sn (.binary .lt (.variable "n") (lit 3))
      (.integer (.boolean false)) sn :=
    .binaryLR (.variable nlookup dnMeta.slot.read) (literal_eval context sn 3 (by norm_num)) (by
      simp only [binary, WordArrays.binary64_lt 6 3 (by norm_num) (by norm_num),
        decide_false, Option.map_some] <;> rfl)
  have guardRun : Exec context sn guardN .normal sn := .ifFalse guardEval (by rfl)
  have declared : Exec context sn declaration3 .normal si :=
    .declareSome (literal_eval context sn 3 (by norm_num)) di
  obtain ⟨middle,k,loopRun,post⟩ := loop_execution context 3 view (by norm_num)
  have bodyExists : ∃ last, ExecList context sn statements
      (.returned (.integer (integer64 (result data start)))) last := by
    by_cases hz : allZero data start 3 3 = true
    · obtain ⟨last,tailRun⟩ := tail_execution context post
      have run : ExecList context sn statements
          (.returned (.integer (integer64
            (Convert3.convert (data start) (data (start+1)) (data (start+2)))))) last :=
        .cons guardRun (.cons declared (.cons
          (by simpa only [loopFlow, if_pos hz] using loopRun) tailRun))
      exact ⟨last, by simpa only [result, if_pos hz] using run⟩
    · have run : ExecList context sn statements
          (.returned (.integer (integer64 sentinel))) middle :=
        .cons guardRun (.cons declared (.abrupt
          (by simpa only [loopFlow, if_neg hz] using loopRun) (by simp)))
      refine ⟨middle, ?_⟩
      simpa only [result, if_neg hz, Convert3.sentinel, Convert3.wordLimit, sentinel,
        show (2 : ℕ)^64 - 1 = 18446744073709551615 by decide] using run
  obtain ⟨last,bodyRun⟩ := bodyExists
  let after : State F := {last.leaveScope entry.scope before.environment with scope := before.scope}
  have snScope : sn.scope = entry.scope := (SourceLocals.declare_frame dn).1.trans
    (SourceLocals.declare_frame da).1
  have params : bindParameters entry PopulationFFT3RecursivePV.convert_bound_ast.parameters
      [.pointer (wordPointer object start), .integer (integer64 6)] = some sn := by
    change bindParameters entry [(.pointer .u64,"a"),(.u64,"n")]
      [.pointer (wordPointer object start),.integer (integer64 6)] = some sn
    simp [bindParameters, da, dn]
  have called : Call context "convert_bound"
      [.pointer (wordPointer object start), .integer (integer64 6)] before
        (.value (.integer (integer64 (result data start)))) after := by
    apply Call.internal (function := PopulationFFT3RecursivePV.convert_bound_ast)
      (entered := sn) (middle := last) selected actual_body params
    · exact Body.finish bodyRun (by intro label he; cases he)
    · exact convert64 (result data start) (result_fits data start digits)
    · simp only [after, snScope]
  have freshEntry : SourceLocalOnly.Fresh before.nextObject entry := by
    refine ⟨we, le_refl _, ?_⟩
    intro cname pointer present
    simp [entry] at present
  have aEffect := SourceLocalOnly.declare_effect freshEntry da
  have nEffect := SourceLocalOnly.declare_effect aEffect.fresh dn
  have bodyEffect := SourceLocalOnly.list_effect bodyRun only_statements nEffect.fresh
  have wholeEffect := (aEffect.trans nEffect).trans bodyEffect
  have oldObjects : ∀ id, id < before.nextObject → after.objects id = before.objects id := by
    intro id old
    have same : last.objects id = before.objects id := wholeEffect.old id old
    change (last.objects id).map _ = before.objects id
    rw [same]
    cases present : before.objects id with
    | none => rfl
    | some obj =>
      have storage : obj.storage ≠ .automatic entry.scope := by
        intro bad
        have hb := well.automatic id obj before.nextScope present bad
        omega
      simp [storage]
  have afterWell : WellScoped after := by
    apply wellScoped_scope (wellScoped_leave wholeEffect.fresh.well entry.scope before.environment)
    have hb := well.current
    have hn := wholeEffect.nextScope
    change before.nextScope+1 ≤ last.nextScope at hn
    change before.scope < last.nextScope
    omega
  have objectBound : before.nextObject ≤ after.nextObject := wholeEffect.nextObject
  have scopeBound : before.nextScope ≤ after.nextScope := by
    have hn := wholeEffect.nextScope
    change before.nextScope+1 ≤ last.nextScope at hn
    change before.nextScope ≤ last.nextScope
    omega
  have repAfter : WordArrayRep after object size data := by
    refine ⟨wholeEffect.mode.trans array.1, ?_, array.2.2⟩
    rw [oldObjects object (well.objectIds _ _ array.2.1)]
    exact array.2.1
  refine ⟨after, called, repAfter, rfl, rfl, afterWell, objectBound, objectBound,
    scopeBound, wholeEffect.mode, wholeEffect.foreign, ?_⟩
  intro id old outside
  exact oldObjects id old

theorem function_statements_unique {F : Type} (context : Context F) :
    ∀ stmt ∈ statements, CompareSource.Unique context stmt := by
  intro stmt member
  simp only [statements, tailStatements, List.mem_append, List.mem_cons,
    List.mem_nil_iff, or_false] at member
  rcases member with (rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact loop_unique context
    | apply CompareSource.return_branch_unique
      simp [overflowExpr, lit, SourcePure.CallFree]
    | exact fun first second => PureDeterminism.simple_unique
        (by simp [declaration3, highDecl, highExpr, lowDecl, lowerExpression,
          returnLower, returnPacked, packedExpr, lit, PureDeterminism.Simple,
          SourcePure.CallFree]) first second

theorem no_labels (label : String) : labelTail label statements = none := by
  rfl

theorem function_body_unique {F : Type} {context : Context F}
    {before a b : State F} {fa fb : Flow}
    (first : Body context statements before statements fa a)
    (second : Body context statements before statements fb b) : fa=fb ∧ a=b := by
  cases first with
  | finish run _ =>
    cases second with
    | finish run' _ => exact CompareSource.list_unique (function_statements_unique context) run run'
    | jump run' target tail => rw [no_labels] at target; cases target
  | jump run target tail => rw [no_labels] at target; cases target

theorem returned_call_unique {F : Type} {context : Context F}
    (selected : findFunction context.program "convert_bound" =
      some PopulationFFT3RecursivePV.convert_bound_ast)
    {before a b : State F} {args : List Value} {value : Value} {outcome : CallResult}
    (first : Call context "convert_bound" args before (.value value) a)
    (second : Call context "convert_bound" args before outcome b) :
    outcome=.value value ∧ b=a := by
  cases first with
  | external absent named foreign => rw [selected] at absent; cases absent
  | internal selectedA shapeA paramsA bodyA convertA finishA =>
    have functionA := Option.some.inj (selected.symm.trans selectedA)
    subst_vars
    have statementsA : statements=_ := Stmt.block.inj (actual_body.symm.trans shapeA)
    subst_vars
    cases second with
    | external absent named foreign => rw [selected] at absent; cases absent
    | internal selectedB shapeB paramsB bodyB convertB finishB =>
      have functionB := Option.some.inj (selected.symm.trans selectedB)
      subst_vars
      have statementsB : statements=_ := Stmt.block.inj (actual_body.symm.trans shapeB)
      subst_vars
      have enteredEq := Option.some.inj (paramsA.symm.trans paramsB)
      subst_vars
      obtain ⟨flowEq,middleEq⟩ := function_body_unique bodyA bodyB
      cases flowEq
      cases middleEq
      have valueEq := Option.some.inj (convertA.symm.trans convertB)
      cases valueEq
      exact ⟨rfl,rfl⟩
    | internalVoid selectedB shapeB void paramsB bodyB finishB =>
      have functionB := Option.some.inj (selected.symm.trans selectedB)
      subst_vars
      cases void
    | internalTerminated selectedB shapeB paramsB bodyB =>
      have functionB := Option.some.inj (selected.symm.trans selectedB)
      subst_vars
      have statementsB : statements=_ := Stmt.block.inj (actual_body.symm.trans shapeB)
      subst_vars
      have enteredEq := Option.some.inj (paramsA.symm.trans paramsB)
      subst_vars
      cases (function_body_unique bodyA bodyB).1
  | internalVoid selectedA shapeA void paramsA bodyA finishA =>
    have functionA := Option.some.inj (selected.symm.trans selectedA)
    subst_vars
    cases void

def Correct {F : Type} (context : Context F) (before : State F)
    (object size start : ℕ) (data : ℕ → ℕ) : Prop :=
  ∃ after, Call context "convert_bound"
      [.pointer (wordPointer object start),.integer (integer64 6)] before
      (.value (.integer (integer64 (result data start)))) after ∧
    WordArrayRep after object size data ∧ MultiplyCall.CallerFrame before after [] ∧
    ∀ anyResult anyAfter, Call context "convert_bound"
      [.pointer (wordPointer object start),.integer (integer64 6)] before anyResult anyAfter →
      anyResult=.value (.integer (integer64 (result data start))) ∧ anyAfter=after

theorem convert_bound_total {F : Type} (context : Context F)
    (selected : findFunction context.program "convert_bound" =
      some PopulationFFT3RecursivePV.convert_bound_ast)
    (before : State F) (object size start : ℕ) (data : ℕ → ℕ)
    (well : WellScoped before) (array : WordArrayRep before object size data)
    (bound : start+6 ≤ size) (digits : ∀ k, k < 6 → data (start+k) < base) :
    Correct context before object size start data := by
  obtain ⟨after, called, rep, frame⟩ :=
    convert_bound_call context selected before object size start data well array bound digits
  exact ⟨after, called, rep, frame, fun _ _ run => returned_call_unique selected called run⟩

end RHFrontier.PopulationFFT.Source3

#print axioms RHFrontier.PopulationFFT.Source3.tail_execution
#print axioms RHFrontier.PopulationFFT.Source3.only_statements
#print axioms RHFrontier.PopulationFFT.Source3.convert_bound_call
#print axioms RHFrontier.PopulationFFT.Source3.function_statements_unique
#print axioms RHFrontier.PopulationFFT.Source3.no_labels
#print axioms RHFrontier.PopulationFFT.Source3.function_body_unique
#print axioms RHFrontier.PopulationFFT.Source3.returned_call_unique
#print axioms RHFrontier.PopulationFFT.Source3.convert_bound_total
