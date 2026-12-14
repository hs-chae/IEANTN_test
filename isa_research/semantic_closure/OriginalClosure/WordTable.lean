import RawInventory

namespace OriginalClosure.WordTable
open FreshFP

/-- Compare each fetched word with its entry once, including entries with no instruction. -/
def scan {α : Type} (matchWord : Option (BitVec 32) → α → Bool) :
    List (BitVec 32) → List α → Bool
  | [],[] => true
  | w::ws,a::as => matchWord (some w) a && scan matchWord ws as
  | _,_ => false

private theorem atWord {α} {matchWord : Option (BitVec 32) → α → Bool}
    {i : Nat} {ws : List (BitVec 32)} {as : List α} {a}
    (checked : scan matchWord ws as=true) (entry : as[i]?=some a) : matchWord ws[i]? a=true := by
  induction i generalizing ws as with
  | zero =>
    cases as with
    | nil => simp at entry
    | cons x as =>
      cases ws with
      | nil => contradiction
      | cons w ws =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at entry
        exact entry ▸ (Bool.and_eq_true_iff.mp checked).1
  | succ i ih =>
    cases as with
    | nil => simp at entry
    | cons x as =>
      cases ws with
      | nil => contradiction
      | cons w ws => exact ih (Bool.and_eq_true_iff.mp checked).2 entry

theorem bound {α} (matchWord : Option (BitVec 32) → α → Bool) (im : Image) (code : Array α)
    (checked : scan matchWord (RoundThirteen.wordStream im.text.toList) code.toList=true) :
    Scalar.bound (fun i => matchWord (Scalar.wordAt im i)) code=true := by
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro i hi
  have inside : i < code.size := Array.mem_range.mp hi
  have atIndex : code[i]? = some code[i] := Array.getElem?_eq_some_iff.mpr ⟨inside,rfl⟩
  have read := atWord (i:=i) checked ((Array.getElem?_toList ..).trans atIndex)
  rw [RoundThirteen.physical_word] at read
  simpa [atIndex] using read

theorem fetched_inside {im : Image} {i : Nat} {w : BitVec 32} (hw : Scalar.wordAt im i=some w) :
    4*i < im.text.size := by
  cases first : im.text[4*i]? with
  | none => simp [Scalar.wordAt,first] at hw
  | some b => exact (Array.getElem?_eq_some_iff.mp first).1

end OriginalClosure.WordTable
