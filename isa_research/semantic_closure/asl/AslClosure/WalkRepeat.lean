import AslClosure.RepeatInputs
import AslClosure.WalkIteration

namespace AslClosure.Ports.Tables.Loop
open BinaryLCM BinaryLCM.ASL Offside Reference

inductive Language | historical | eac1 deriving DecidableEq

/-- The result is the condition value for which the selected source repeats. -/
def repeatWhen : Language → Option Bool
  | .historical => do
    guard (RepeatInputs.grammar == ["| repeat indented_block until expr ; EOL           :: :: Repeat"] &&
      RepeatInputs.typed == ["| Stmt_Repeat(b, c, loc) ->","let b' = tc_stmts env loc b in",
        "let c' = check_expr env loc type_bool c in","Stmt_Repeat(b', c', loc)"])
    let ["| Stmt_Repeat(b, c, loc) ->","let rec eval _ =","eval_stmts env b;",test,"eval ()","in","eval ()"] :=
      RepeatInputs.historical | none
    match test with
    | "if to_bool loc (eval_expr loc env c) then" => return true
    | "if not (to_bool loc (eval_expr loc env c)) then" => return false
    | _ => none
  | .eac1 => do
    guard (RepeatInputs.repeatArm.contains "s =: S_Repeat(body, e, e_limit_opt);" &&
      RepeatInputs.repeatArm.contains "eval_block(env, body) -> Continuing(g2, env1);")
    let [exit,cont] := RepeatInputs.decideLoop.splitOn "case continue {" | none
    guard (exit.head? == some "case exit {" && exit.contains "b != is_while;" && cont.contains "b = is_while;" &&
      cont.contains "eval_block(env1, body) -> Continuing(g2, env2);")
    let call ← RepeatInputs.repeatArm.find? (·.startsWith "eval_loop(env1, ")
    let _ :: raw :: _ := call.toList.splitOn ',' | none
    let arg := String.ofList (raw.dropWhile (· == ' '))
    match arg with | "False" => return false | "True" => return true | _ => none

theorem historical_when : repeatWhen .historical = some true := by decide +kernel
theorem published_when : repeatWhen .eac1 = some false := by decide +kernel

/-- A finite big-step trace under a post-test condition. The body executes
before every test. Any number of iterations is allowed. -/
inductive Repeats (again : Bool) (body : State → Option State) : State → List State → Prop
  | last {s t} (ran : body s = some t) (exit : t.stop = some (!again)) : Repeats again body s [t]
  | more {s t later} (ran : body s = some t) (next : t.stop = some again)
      (rest : Repeats again body t later) : Repeats again body s (t :: later)

theorem unique_trace {again : Bool} {body : State → Option State} {s : State} {x y : List State}
    (hx : Repeats again body s x) (hy : Repeats again body s y) : x = y := by
  induction hx generalizing y with
  | last ran stop =>
    cases hy with
    | last ran' _ => simp_all
    | more ran' next _ =>
      have eq := Option.some.inj (ran.symm.trans ran')
      subst_vars
      cases again <;> simp_all
  | more ran next rest ih =>
    cases hy with
    | last ran' stop =>
      have eq := Option.some.inj (ran.symm.trans ran')
      subst_vars
      cases again <;> simp_all
    | more ran' _ tail =>
      have eq := Option.some.inj (ran.symm.trans ran')
      subst_vars
      rw [ih tail]

/-- The reached profile always ends within two reads, even when the historical
guard stops after one. The relation above supplies unbounded trace uniqueness. -/
def oneOrTwo (lang : Language) (body : State → Option State) (s : State) : Option (State × Option State) := do
  let again ← repeatWhen lang
  let t ← body s
  if (← t.stop) != again then return (t,none)
  let u ← body t
  guard ((← u.stop) != again)
  return (t,some u)

theorem compare (body : State → Option State) (s t u : State) (first : body s = some t)
    (atTable : t.stop = some false) (second : body t = some u) (atLeaf : u.stop = some true) :
    oneOrTwo .eac1 body s = some (t,some u) ∧ oneOrTwo .historical body s = some (t,none) ∧
    Repeats false body s [t,u] ∧ Repeats true body s [t] := by
  refine ⟨?_,?_,.more first atTable (.last second atLeaf),.last first atTable⟩
  · simp only [oneOrTwo,published_when,first,atTable,second,atLeaf,Option.bind_eq_bind,Option.bind_some]
    rfl
  · simp only [oneOrTwo,historical_when,first,atTable,Option.bind_eq_bind,Option.bind_some]
    rfl

end AslClosure.Ports.Tables.Loop
