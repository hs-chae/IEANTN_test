import EarlyReturn.Behavior

namespace EarlyReturn.Graphs

/-- A graph supplied by an operand is opaque. The other constructors are the
 actual outer combinators in the EAC1 SReturn and WriteFolder rules. -/
inductive Graph (δ κ α : Type)
  | empty | operand (graph : δ) | write (id : κ) (v : Value α)
  | data (a b : Graph δ κ α) | po (a b : Graph δ κ α)

def loaded : Bool := Input.published.contains "new_g := ordered_data(g1, g2);" &&
  Input.published.contains "write_identifier(wid, v) -> g2;" &&
  Input.returnWrites.contains "id := fresh_identifier();" &&
  Input.returnWrites.contains "write_identifier(id, v) -> g1;" &&
  Input.returnWrites.contains "write_folder(vms1) -> (vs1, g2);" &&
  Input.returnWrites.contains "g1_g2 := ordered_data(g1, g2);" &&
  Input.returnWrites.contains "new_g := ordered_po(g, g1_g2);" &&
  Input.reference.contains "let* () = B.on_write_identifier (return_identifier i) scope v in" &&
  Input.reference.contains "return_return new_env (List.rev vs) |: SemanticsRule.SReturn" &&
  Input.reference.contains "return_return env1 [ v ] |: SemanticsRule.SReturn" &&
  Input.reference.contains "| S_Return None -> return_return env [] |: SemanticsRule.SReturn"

theorem rules_loaded : loaded = true := by decide +kernel

def Result.mapValue (f : β → γ) : Result σ χ β → Result σ χ γ
  | .stop s err => .stop s err
  | .ok s v => .ok s (f v)

def evalList (eval : ε → σ → Result σ χ β) : List ε → σ → Result σ χ (List β)
  | [],s => .ok s []
  | x::xs,s => (eval x s).bind fun t v => (evalList eval xs t).bind fun u vs => .ok u (v::vs)

def folder (id : Nat → κ) (n : Nat) : List (Value α × δ) → Graph δ κ α
  | [] => .empty
  | (v,g)::rest => .po (.operand g) (.data (.write (id n) v) (folder id (n+1) rest))

def operands : Graph δ κ α → List δ
  | .empty | .write .. => []
  | .operand g => [g]
  | .data x y | .po x y => operands x ++ operands y

def writes : Graph δ κ α → List (κ × Value α)
  | .empty | .operand _ => []
  | .write i v => [(i,v)]
  | .data x y | .po x y => writes x ++ writes y

def numbered (id : Nat → κ) (n : Nat) : List (Value α × δ) → List (κ × Value α)
  | [] => []
  | (v,_)::vs => (id n,v)::numbered id (n+1) vs

theorem contents (id : Nat → κ) (n : Nat) (vs : List (Value α × δ)) :
    operands (folder id n vs) = vs.map Prod.snd ∧ writes (folder id n vs) = numbered id n vs := by
  induction vs generalizing n with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih => obtain ⟨v,g⟩ := x; simp [folder,writes,operands,numbered,ih (n+1)]

def execute (id : Nat → κ) (eval : ε → σ → Result σ χ (Value α × δ)) (s : σ) (term : Term ε) :
    Option (Result σ χ (List (Value α) × Graph δ κ α)) := if loaded then some (match term with
  | .bare => .ok s ([],.empty)
  | .single x => Result.mapValue (fun (v,g) => ([v],.data (.operand g) (.write (id 0) v))) (eval x s)
  | .tuple xs => Result.mapValue (fun vs => (vs.map Prod.fst,folder id 0 vs)) (evalList eval xs s)) else none

theorem erase_list (eval : ε → σ → Result σ χ (Value α × δ)) (xs : List ε) (s : σ) :
    Result.mapValue (List.map Prod.fst) (evalList eval xs s) = legacyList (fun e t => Result.mapValue Prod.fst (eval e t)) xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    cases h : eval e s with
    | stop t reason => simp [evalList,legacyList,h,Result.mapValue,Result.bind]
    | ok t v =>
      simp only [evalList,legacyList,h,Result.bind]
      change Result.mapValue _ ((evalList eval xs t).bind _) = (legacyList _ xs t).bind _
      rw [← ih t]; cases evalList eval xs t <;> rfl

/-- Hiding the return graph changes neither returned values, operand effects in
 the store, nor any abnormal outcome. `contents` records the graph that is hidden. -/
theorem projection (id : Nat → κ) (eval : ε → σ → Result σ χ (Value α × δ)) (s : σ) (term : Term ε) :
    (execute id eval s term).map (Result.mapValue Prod.fst) =
      interpreted (fun e t => Result.mapValue Prod.fst (eval e t)) s term := by
  cases term with
  | bare => simp [execute,rules_loaded,interpreted,bindings.1,original,observe,legacy,Result.mapValue]
  | single e => cases h : eval e s <;> simp [execute,rules_loaded,interpreted,bindings.1,original,observe,legacy,h,Result.mapValue,Result.bind]
  | tuple es =>
    simp only [execute,rules_loaded,ite_true,Option.map_some,interpreted,bindings.1,Option.bind_some,original]
    rw [← erase_list eval es s]; cases evalList eval es s <;> rfl

end EarlyReturn.Graphs
