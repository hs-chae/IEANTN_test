import OriginalSchedule

namespace RoundFourteen

structure Totals where
  bounds : Nat
  tests : Nat
  guards : Nat
  candidates : Nat
  reused : Nat
  deriving DecidableEq, Repr, Inhabited

def Totals.zero : Totals := ⟨0,0,0,0,0⟩
def Totals.plus (a b : Totals) : Totals :=
  ⟨a.bounds+b.bounds,a.tests+b.tests,a.guards+b.guards,
   a.candidates+b.candidates,a.reused+b.reused⟩

private theorem zero_plus (a : Totals) : Totals.zero.plus a=a := by
  cases a; simp [Totals.zero,Totals.plus]

private theorem plus_assoc (a b c : Totals) : (a.plus b).plus c=a.plus (b.plus c) := by
  cases a; cases b; cases c; simp [Totals.plus,Nat.add_assoc]

def increment (prior : Option Event) (e : Event) : Totals :=
  match e.site with
  | .bound => ⟨1,0,0,0,0⟩
  | .guard => ⟨0,0,1,0,0⟩
  | .test =>
    let reused := prior == some ⟨.guard,e.numerator,e.denominator⟩
    ⟨0,1,0,if e.denominator == 2 then 1 else 0,if reused then 1 else 0⟩

def tally : Option Event → List Event → Totals
  | _, [] => .zero
  | prior, e::es => (increment prior e).plus (tally (some e) es)

private def lastSeen : Option Event → List Event → Option Event
  | prior,[] => prior
  | _,e::es => lastSeen (some e) es

private theorem tally_append (prior : Option Event) (xs ys : List Event) :
    tally prior (xs++ys) = (tally prior xs).plus (tally (lastSeen prior xs) ys) := by
  induction xs generalizing prior with
  | nil => exact (zero_plus _).symm
  | cons x xs ih =>
    simp only [List.cons_append,tally,lastSeen,ih,plus_assoc]

def rowTotals : UInt64 → List Nat → Totals
  | _,[] => .zero
  | lo,p::ps => (tally none (rowLog lo)).plus (rowTotals p.toUInt64 ps)

theorem tally_rows (lo : UInt64) (ps : List Nat) (prior : Option Event) :
    tally prior (rowsLog lo ps) = rowTotals lo ps := by
  induction ps generalizing lo prior with
  | nil => rfl
  | cons p ps ih => rw [rowsLog,tally_append,ih]; rfl

end RoundFourteen
