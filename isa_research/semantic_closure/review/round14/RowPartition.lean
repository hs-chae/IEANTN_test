import Accounting

namespace RoundFourteen
open FreshA64 FreshA64.Application

def acceptedTest (active : Option Word) (e : Event) :=
  e.site == .test && active == some e.numerator

/-- Consume one actual returned word at every outer-bound division. -/
def savedTests : Option Word → List Nat → List Event → Nat
  | _,_,[] => 0
  | active,ps,e::es =>
    if e.site = .bound then savedTests (ps.head?.map Nat.toUInt64) ps.tail es else
    (if acceptedTest active e then 1 else 0) + savedTests active ps es

private theorem trial_no_bound (k n d) :
    ∀ e ∈ trialLog k n d, e.site ≠ .bound := by
  induction k generalizing d with
  | zero => simp [trialLog]
  | succ k ih =>
    rw [trialLog]
    split
    · simp [List.forall_mem_cons]
    · split
      · simp only [List.forall_mem_cons]; exact ⟨by decide,by decide,ih _⟩
      · simp [List.forall_mem_cons]

private theorem desc_no_bound (k lo n) :
    ∀ e ∈ descLog k lo n, e.site ≠ .bound := by
  induction k generalizing n with
  | zero => simp [descLog]
  | succ k ih =>
    rw [descLog]
    split
    · simp
    · split
      · exact List.forall_mem_append.mpr ⟨trial_no_bound 310 n 2,ih _⟩
      · simpa only [List.append_nil] using trial_no_bound 310 n 2

private theorem saved_append (active : Option Word) (ps : List Nat) (xs ys : List Event)
    (clear : ∀ e ∈ xs, e.site ≠ .bound) :
    savedTests active ps (xs++ys)=xs.countP (acceptedTest active) + savedTests active ps ys := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp clear
    simp only [List.cons_append,savedTests,head,ite_false,ih tail,List.countP_cons]
    split <;> omega

def keptTotals : Word → List Nat → Nat
  | _,[] => 0
  | lo,p::ps => (rowLog lo).countP (acceptedTest (some p.toUInt64)) + keptTotals p.toUInt64 ps

theorem saved_rows (lo : Word) (ps : List Nat) (active : Option Word) :
    savedTests active ps (rowsLog lo ps)=keptTotals lo ps := by
  induction ps generalizing lo active with
  | nil => rfl
  | cons p ps ih =>
    simp only [rowsLog,rowLog,List.cons_append,savedTests,List.head?_cons,Option.map_some,
      List.tail_cons,ite_true,keptTotals,List.countP_cons]
    rw [saved_append _ _ _ _ (desc_no_bound 64 lo (upper lo)),ih]
    rfl

end RoundFourteen
