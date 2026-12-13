import AslClosure.Procedures
import AslClosure.ConditionRules
import ASLLang.Bindings
import Lean.Util.FoldConsts

namespace AslClosure.Legacy.Condition
open BinaryLCM.ASL

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

/-- All reads of an architectural field first resolve the global PSTATE record. -/
def value : Control.Value → Expr
  | .bits w x => .lit (.bits w x)
  | .cond => .var "cond"
  | .slice hi lo => .slice (.var "cond") hi lo
  | .flag k => .field (.var "PSTATE") ((k.drop 7).toString)

def pred : Control.Pred → Expr
  | .yes => .lit (.bool true)
  | .var => .var "result"
  | .eq neg x y => .eqBits neg (value x) (value y)
  | .conj x y => .boolAnd (pred x) (pred y)
  | .neg x => .boolNot (pred x)

def branches (xs : List (Nat × Nat × Control.Pred)) : Arms :=
  xs.foldr (fun (w,x,p) rest => .arm w x none (.set "result" (pred p)) rest) .none

/-- A non-matching width is a fault. For equal widths, a match executes the selected
assignment in a child scope and preserves writes into the enclosing result binding. -/
def firstWrite (r : Rules) (s : Env) (w x : Nat) : List (Nat × Nat × Control.Pred) → Outcome
  | [] => .fault s
  | (w',k,p)::xs =>
    if w' != w then .fault s else
      if k == x then exitScope (run r (child s) (.set "result" (pred p)))
      else firstWrite r s w x xs

theorem ordered_writes (s : Env) (w x : Nat) (rows : List (Nat × Nat × Control.Pred)) :
    select standard s (.bits w x) (branches rows) = firstWrite standard s w x rows := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
    obtain ⟨n,k,p⟩ := row
    by_cases hw : n = w
    · subst n
      by_cases he : k = x
      · subst k
        simp [branches,select,firstWrite,standard]
      · have hne : (k == x) = false := beq_eq_false_iff_ne.mpr he
        simpa [branches,select,firstWrite,standard,hne] using ih
    · simp [branches,select,firstWrite,hw]

theorem conjunction_skips_right (r : Rules) (s : Env) (left right : Expr)
    (h : left.eval r s = some (.bool false)) :
    (Expr.boolAnd left right).eval r s = some (.bool false) := by simp [Expr.eval,h]

theorem conjunction_runs_right (r : Rules) (s : Env) (left right : Expr)
    (h : left.eval r s = some (.bool true)) :
    (Expr.boolAnd left right).eval r s = right.eval r s := by simp [Expr.eval,h]

/-- A dependency-free boolean scalar stays pending in every nested modification set.
The checker emits that scalar's declaration before the top-level statements. -/
def prependResult (modified : List String) (body : Stmt) : Stmt :=
  if pauseImplicit [] modified then .seq (.declareBool "result") body else .unmatched

def procedure (p : Control.Procedure) : Procedure :=
  ⟨"ConditionHolds",[("cond",.bits 4)],.bool,
   prependResult ["result"]
     (.seq (.onCase (value p.selector) (branches p.cases))
       (.seq (.branch (pred p.guardExpr) (.set "result" (pred p.update)) .skip)
         (.ret (.var "result"))))⟩

def flags (i : Control.Inputs) : Value := .recordBits
  [("N",1,i.n.toNat),("Z",1,i.z.toNat),("C",1,i.c.toNat),("V",1,i.v.toNat)]

def executeWith (r : Rules) (p : Control.Procedure) (i : Control.Inputs) : Option Bool := do
  let (.bool b,_) ← call r (procedure p) ⟨[],[("PSTATE",flags i)],[]⟩
    [.bits 4 i.condition.toNat] | none
  return b

abbrev execute := executeWith standard

def officialText : {src : String // XML.sharedBody SharedDocument.tree0
    "shared/functions/system/ConditionHolds" = some src} :=
  ⟨Source.conditionText,SharedBindings.from_ConditionHolds⟩

def program : Option Control.Procedure := Control.parse officialText.val

open Lean Elab Tactic in
theorem parses : Control.parse Source.conditionText = some Control.procedure := by
  run_tac
    let env := (← getEnv).setExporting false
    let some ci := env.find? ``Control.condition_agreement | throwError "missing source theorem"
    let some n := (ci.value? true).get!.getUsedConstants.toList.find? (fun n =>
      privateToUserName n == `BinaryLCM.ASL.Control.parses) | throwError "missing parser theorem"
    (← getMainGoal).assign (mkConst n)

theorem program_eq : program = some Control.procedure := by
  exact parses

attribute [irreducible] program

def sourced (i : Control.Inputs) : Bool := (do
  let r ← readRules
  guard conditionRules
  guard (usesBody "ConditionHolds")
  executeWith r (← program) i).getD false

def caseFrom (p : Control.Procedure) (s : Env) : Outcome :=
  match (value p.selector).eval standard s with
  | some (.bits w x) => firstWrite standard s w x p.cases
  | some v => select standard s v (branches p.cases)
  | none => .fault s

theorem case_eval (p : Control.Procedure) (s : Env) :
    run standard s (.onCase (value p.selector) (branches p.cases)) = caseFrom p s := by
  rw [run]
  unfold caseFrom
  cases h : (value p.selector).eval standard s with
  | none => rfl
  | some v =>
    cases v <;> first | exact ordered_writes _ _ _ _ | rfl

def formals (i : Control.Inputs) : Env :=
  ⟨[[("cond",.bits 4 i.condition.toNat)]],[("PSTATE",flags i)],[]⟩

def bodyLocals (i : Control.Inputs) : Env :=
  {formals i with locals := [("result",.uninitialized)] :: (formals i).locals}

def afterCase (p : Control.Procedure) : Outcome → Outcome
  | .next s => run standard s (.seq (.branch (pred p.guardExpr) (.set "result" (pred p.update)) .skip)
                                  (.ret (.var "result")))
  | interrupted => interrupted

theorem eval_body (p : Control.Procedure) (i : Control.Inputs) :
    run standard (formals i) (.block (procedure p).body) =
      exitScope (afterCase p (caseFrom p (bodyLocals i))) := by
  rw [run]
  apply congrArg exitScope
  change run standard (child (formals i)) (.seq (.declareBool "result") _) = _
  rw [run,run]
  change run standard (bodyLocals i) (.seq (.onCase (value p.selector) (branches p.cases)) _) = _
  rw [run,case_eval]
  cases caseFrom p (bodyLocals i) <;> rfl

def observe : Outcome → Option Bool
  | .returned _ (.bool b) => some b
  | _ => none

theorem execute_summary (p : Control.Procedure) (i : Control.Inputs) : execute p i =
    observe (exitScope (afterCase p (caseFrom p (bodyLocals i)))) := by
  have h : i.condition.toNat < 16 := i.condition.isLt
  have bindFormals : bindArgs [("cond",Ty.bits 4)] [.bits 4 i.condition.toNat] =
      some [("cond",.bits 4 i.condition.toNat)] := by simp [bindArgs,accepts,h,guard]
  unfold execute executeWith call
  dsimp only [procedure]
  rw [bindFormals]
  simp only [Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  change ((match run standard (formals i) (.block (procedure p).body) with
    | .returned s v => (guard (accepts Ty.bool v) : Option Unit).bind
        (fun _ => some (v,{s with locals := []}))
    | _ => none) : Option (Value × Env)).bind
      (fun pair => match pair with | (.bool b,_) => some b | _ => none) = _
  rw [eval_body]
  cases exitScope (afterCase p (caseFrom p (bodyLocals i))) with
  | returned s v => cases v <;> rfl
  | _ => rfl

/-- All 16 codes crossed with every setting of all four independently read flags. -/
theorem execution_agrees (i : Control.Inputs) :
    execute Control.procedure i = Control.execute Control.procedure i := by
  obtain ⟨cc,n,z,c,v⟩ := i
  rw [execute_summary]
  exact (by decide +kernel : ∀ (cnd : BitVec 4) (n z c v : Bool),
    observe (exitScope (afterCase Control.procedure (caseFrom Control.procedure (bodyLocals ⟨cnd,n,z,c,v⟩)))) =
      Control.execute Control.procedure ⟨cnd,n,z,c,v⟩) cc n z c v

theorem sourced_equal : sourced = BinaryLCM.LanguageReference.condition := by
  funext i
  rw [sourced,read_checked,condition_rules_checked,condition_body_dispatched,program_eq,
    BinaryLCM.LanguageReference.condition,parses]
  change (execute Control.procedure i).getD false = (Control.execute Control.procedure i).getD false
  rw [execution_agrees]

end AslClosure.Legacy.Condition
