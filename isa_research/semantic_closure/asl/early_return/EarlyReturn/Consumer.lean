import EarlyReturn.Behavior
import AslClosure.Procedures
import AslClosure.PageReturn

namespace EarlyReturn.Consumer
open AslClosure.Legacy
set_option maxRecDepth 65000
set_option maxHeartbeats 14000000

private def operand (r : Rules) (e : Expr) (s : Env) : Result Env Unit (EarlyReturn.Value AslClosure.Legacy.Value) :=
  match e.eval r s with
  | none => .stop s (.error ())
  | some v => .ok s (.scalar v)

/-- The shared rule interprets the original value-return AST. The earlier
truth table also supports the intentionally altered non-escaping test rule. -/
def returned (r : Rules) (s : Env) (e : Expr) : Outcome :=
  match interpreted (operand r) s (.single e) with
  | some (.ok t [.scalar v]) => if r.returnEscapes then .returned t v else .next t
  | _ => .fault s

theorem returned_eq (r : Rules) (s : Env) (e : Expr) : returned r s e = AslClosure.Legacy.run r s (.ret e) := by
  simp only [returned,interpreted,bindings.1,Option.bind_some,original,operand,AslClosure.Legacy.run]
  cases h : e.eval r s <;> rfl

mutual
def run (r : Rules) (s : Env) : Stmt → Outcome
  | .ret e => returned r s e
  | .seq p q => match run r s p with | .next t => run r t q | t => t
  | .branch e yes no => match e.eval r s with
    | some (.bool true) => exitScope (run r (child s) yes)
    | some (.bool false) => exitScope (run r (child s) no)
    | _ => .fault s
  | .block p => exitScope (run r (child s) p)
  | .onCase e arms => match e.eval r s with | some v => select r s v arms | none => .fault s
  | .skip => .next s | .unmatched => .fault s | .unpred => .thrownUnpredictable s
  | .decl t x e => match e.eval r s with
    | some v => if accepts t v then ((s.declare x v).map Outcome.next).getD (.fault s) else .fault s
    | none => .fault s
  | .set x e => ((e.eval r s).bind (s.assign x) |>.map Outcome.next).getD (.fault s)
  | .declareBool x => ((s.declare x .uninitialized).map Outcome.next).getD (.fault s)
def select (r : Rules) (s : Env) (v : AslClosure.Legacy.Value) : Arms → Outcome
  | .none => .fault s
  | .otherwise p => exitScope (run r (child s) p)
  | .arm w n guard_ p tail => match v with
    | .bits width val => if w != width then .fault s else
        let match_ := n == val
        let test : Option Bool := if !match_ then some false else
          match guard_ with
          | none => some true
          | some e => do
            let .bool b ← e.eval r s | none
            return b
        match test with
        | none => .fault s
        | some b => if b == r.matchedTakesBody then exitScope (run r (child s) p) else select r s v tail
    | _ => .fault s
end

mutual
theorem run_agrees (r : Rules) (s : Env) (p : Stmt) : run r s p = AslClosure.Legacy.run r s p := by
  cases p with
  | ret e => exact returned_eq r s e
  | seq p q =>
    rw [run,AslClosure.Legacy.run,run_agrees r s p]
    cases AslClosure.Legacy.run r s p <;> simp only [run_agrees r _ q]
  | branch e y n =>
    simp only [run,AslClosure.Legacy.run,run_agrees r (child s) y,run_agrees r (child s) n]
    cases e.eval r s with
    | none => rfl
    | some v => cases v <;> rfl
  | block p => simp only [run,AslClosure.Legacy.run,run_agrees r (child s) p]
  | onCase e arms =>
    rw [run,AslClosure.Legacy.run]
    cases e.eval r s with | none => rfl | some v => exact select_agrees r s v arms
  | skip | unmatched | unpred | decl | set | declareBool => rfl
theorem select_agrees (r : Rules) (s : Env) (v : AslClosure.Legacy.Value) (a : Arms) :
    select r s v a = AslClosure.Legacy.select r s v a := by
  cases a with
  | none => rfl
  | otherwise p => simp only [select,AslClosure.Legacy.select,run_agrees r (child s) p]
  | arm w n g p tail =>
    cases v <;> simp only [select,AslClosure.Legacy.select,run_agrees r (child s) p,select_agrees r s _ tail]
    rename_i width val
    by_cases same : w = width <;> simp [same]
    by_cases equal : n = val <;> simp [equal]
    cases g with
    | none => rfl
    | some e => cases he : e.eval r s with
                | none => rfl
                | some x => cases x <;> rfl
end

theorem run_function : run = AslClosure.Legacy.run := funext fun r => funext fun s => funext fun p => run_agrees r s p

end EarlyReturn.Consumer
