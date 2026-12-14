import EarlyReturn.Language
namespace EarlyReturn

def Term.spelling : Term ε → Spelling
  | .bare => .bare | .single _ => .single | .tuple _ => .tuple

def interpreted (eval : ε → σ → Result σ χ (Value α)) (s : σ) (term : Term ε) :=
  readLegacy.bind fun rules => observe term (original rules eval s term)

def Published (eval : ε → σ → Result σ χ (Value α)) (term : Term ε) (s : σ)
    (out : Result σ χ (List (Value α))) : Prop :=
  ∃ r, readDDI = some r ∧ term.spelling ∈ r.forms ∧ r.ordered = true ∧ Delivered eval term s out

theorem sourced (eval : ε → σ → Result σ χ (Value α)) (s : σ) (term : Term ε) (out) :
    interpreted eval s term = some out ↔ Published eval term s out := by
  have form : term.spelling ∈ ddi.forms := by cases term <;> simp [Term.spelling,ddi]
  simp only [interpreted,bindings.1,Option.bind_some,exact_return]
  constructor
  · intro h; exact ⟨ddi,bindings.2,form,rfl,h⟩
  · rintro ⟨_,_,_,_,h⟩; exact h

/-- An actual function catches a valued return. A procedure catches an empty
return, the empty tuple used by primitive procedures, or ordinary fallthrough.
A mismatched signal escapes the catcher. -/
inductive Boundary | function | procedure deriving DecidableEq
inductive Crossing (α : Type)
  | value (v : Value α)
  | unit
  | missing
  | escaped (payload : Option (Value α))

def catchReturn (kind : Boundary) : Signal α → Crossing α
  | .next => if kind == .function then .missing else .unit
  | .returned none => if kind == .procedure then .unit else .escaped none
  | .returned (some v) =>
    match kind,v with
    | .function,_ => .value v
    | .procedure,.tuple [] => .unit
    | .procedure,_ => .escaped (some v)

def boundaryLoaded : Bool := Input.funcBoundary.contains "| Return (Some v) -> v" &&
  Input.funcBoundary.contains "raise (EvalError (loc, \"no return statement\"))" &&
  Input.procBoundary.contains "| Return None -> ()" &&
  Input.procBoundary.contains "| Return (Some (VTuple [])) -> ()" &&
  Input.funcBoundary.contains "| Throw (l, ex) -> raise (Throw (l, ex))" &&
  Input.procBoundary.contains "| Throw (l, ex) -> raise (Throw (l, ex))"
theorem boundary_loaded : boundaryLoaded = true := by decide +kernel

def call (kind : Boundary) : Result σ χ (Signal α) → Option (Result σ χ (Crossing α))
  | .stop t e => if boundaryLoaded then some (.stop t e) else none
  | .ok t v => if boundaryLoaded then some (.ok t (catchReturn kind v)) else none

theorem call_outcomes (s : σ) (v : Value α) (xs : List (Value α)) (a : α) (e : Abrupt χ) (b : Boundary) :
    call (χ := χ) .function (.ok s (.returned (some v))) = some (.ok s (.value v)) ∧
    call (α := α) (χ := χ) .function (.ok s .next) = some (.ok s .missing) ∧
    call (α := α) (χ := χ) .function (.ok s (.returned none)) = some (.ok s (.escaped none)) ∧
    call (α := α) (χ := χ) .procedure (.ok s .next) = some (.ok s .unit) ∧
    call (α := α) (χ := χ) .procedure (.ok s (.returned none)) = some (.ok s .unit) ∧
    call (α := α) (χ := χ) .procedure (.ok s (.returned (some (.tuple [])))) = some (.ok s .unit) ∧
    call (χ := χ) .procedure (.ok s (.returned (some (.scalar a)))) = some (.ok s (.escaped (some (.scalar a)))) ∧
    call (χ := χ) .procedure (.ok s (.returned (some (.tuple (v::xs))))) = some (.ok s (.escaped (some (.tuple (v::xs))))) ∧
    call (α := α) b (.stop s e) = some (.stop s e) := by simp [call,boundary_loaded,catchReturn]

def sequence (r : LegacyRules) (head : Result σ χ (Signal α)) (rest : σ → Result σ χ (Signal α)) :=
  head.bind fun t signal => match signal with
  | .next => rest t
  | .returned v => if r.sequencesStop then .ok t (.returned v) else rest t

theorem exits (s : σ) (v : Option (Value α)) (err : Abrupt χ) (suffix : σ → Result σ χ (Signal α)) :
    sequence legacy (.ok s (.returned v)) suffix = .ok s (.returned v) ∧
    sequence legacy (.stop s err) suffix = .stop s err ∧
    sequence legacy (.ok s .next) suffix = suffix s := ⟨rfl,rfl,rfl⟩

end EarlyReturn
