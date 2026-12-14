import RowPartition

namespace RoundFourteen
open Lean Elab Command

set_option maxRecDepth 131072
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false

private theorem join_rows {lo p ps a b c d}
    (head : tally none (rowLog lo)=a ∧ (rowLog lo).countP (acceptedTest (some p.toUInt64))=b)
    (tail : rowTotals p.toUInt64 ps=c ∧ keptTotals p.toUInt64 ps=d) :
    rowTotals lo (p::ps)=a.plus c ∧ keptTotals lo (p::ps)=b+d := by
  simp [rowTotals,keptTotals,head.1,head.2,tail.1,tail.2]

def certNil : List Nat := []
theorem certEnd : rowTotals 90281 certNil=Totals.zero ∧ keptTotals 90281 certNil=0 := ⟨rfl,rfl⟩

/- Generate small kernel reductions rather than first constructing the entire
   179,993-element stream in one kernel conversion. The compiled evaluation
   below only proposes the numeral on each right-hand side. -/
run_cmd do
  let rows := FreshA64.Application.expected
  let pairs := (3273::rows).zip rows
  let init : Totals := .zero
  let mut acc := init
  let mut kept := 0
  let mut suffix := mkIdent `certNil
  let mut tail := mkIdent `certEnd
  for (i,(lo,p)) in pairs.reverse.zipIdx.map (fun (v,k) => (k,v)) do
    let log := rowLog lo.toUInt64
    let votes := tally none log
    let saved := log.countP (acceptedTest (some p.toUInt64))
    acc := votes.plus acc
    kept := saved + kept
    let n := fun k : Nat => Syntax.mkNumLit (toString k)
    let total := fun a : Totals => `(Totals.mk $(n a.bounds) $(n a.tests) $(n a.guards) $(n a.candidates) $(n a.reused))
    let fresh := mkIdent (Name.mkSimple s!"suffix{i}")
    let reduction := mkIdent (Name.mkSimple s!"reduction{i}")
    let chain := mkIdent (Name.mkSimple s!"chain{i}")
    let lo' := n lo
    let p' := n p
    elabCommand (← `(def $fresh : List Nat := $p' :: $suffix))
    elabCommand (← `(theorem $reduction :
      tally none (rowLog $lo')=$(← total votes) ∧
      (rowLog $lo').countP (acceptedTest (some ($p' : Nat).toUInt64))=$(n saved) := by decide +kernel))
    elabCommand (← `(theorem $chain :
      rowTotals $lo' $fresh=$(← total acc) ∧ keptTotals $lo' $fresh=$(n kept) :=
      join_rows $reduction $tail))
    suffix := fresh
    tail := chain

theorem checked_census :
    rowTotals 3273 FreshA64.Application.expected=⟨454,91432,88107,3779,87653⟩ ∧
    keptTotals 3273 FreshA64.Application.expected=64190 := by
  have h : FreshA64.Application.expected = suffix453 := by decide +kernel
  rw [h]
  exact chain453

#print axioms checked_census
end RoundFourteen
