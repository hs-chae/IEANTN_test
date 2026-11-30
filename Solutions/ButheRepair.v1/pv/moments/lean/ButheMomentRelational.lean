/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheMomentFuel
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ButheRepair.MomentPV.Execution
open GoldbachDirect

/-- A proof view over the existing scalar-C AST, not another executable semantics. -/
inductive Judgment where
  | expression (env : Env) (e : Expr) (value : Nat)
  | arguments (env : Env) (es : List Expr) (values : List Nat)
  | statement (env : Env) (s : Stmt) (result : Flow)
  | sequence (env : Env) (ss : List Stmt) (result : Flow)
  | function (name : String) (values : List Nat) (value : Nat)

def Realizes (fuel : Nat) : Judgment → Prop
  | .expression env e value => expr fuel env e = some value
  | .arguments env es values => args fuel env es = some values
  | .statement env s result => stmt fuel env s = some result
  | .sequence env ss result => items fuel env ss = some result
  | .function name values value => call fuel name values = some value

/-- Every premise below is a checked word operation or a smaller AST derivation. -/
inductive Derivation : Judgment → Prop where
  | literal {env value suffix} (safe : checked value = some value) :
      Derivation (.expression env (.literal (.integer value suffix)) value)
  | variable {env name value} (found : lookup env name = some value) :
      Derivation (.expression env (.variable name) value)
  | paren {env e value} (run : Derivation (.expression env e value)) :
      Derivation (.expression env (.paren e) value)
  | castU64 {env e value} (run : Derivation (.expression env e value)) :
      Derivation (.expression env (.cast .u64 e) value)
  | castULL {env e value} (run : Derivation (.expression env e value)) :
      Derivation (.expression env (.cast .ull e) value)
  | binary {env op left right a b value}
      (leftRun : Derivation (.expression env left a))
      (rightRun : Derivation (.expression env right b))
      (operation : binary op a b = some value) :
      Derivation (.expression env (.binary op left right) value)
  | exprCall {env name es values value}
      (arguments : Derivation (.arguments env es values))
      (function : Derivation (.function name values value)) :
      Derivation (.expression env (.call name es) value)
  | argsNil {env} : Derivation (.arguments env [] [])
  | argsCons {env e es value values}
      (first : Derivation (.expression env e value))
      (rest : Derivation (.arguments env es values)) :
      Derivation (.arguments env (e::es) (value::values))
  | block {env ss result} (run : Derivation (.sequence env ss result)) :
      Derivation (.statement env (.block ss) (closeScope env result))
  | declare {env name e value} (run : Derivation (.expression env e value)) :
      Derivation (.statement env (.declare .u64 name (some e))
        (.continuing ((name,value)::env)))
  | assign {env name e value next}
      (run : Derivation (.expression env e value)) (write : assign env name value = some next) :
      Derivation (.statement env (.assign (.variable name) e) (.continuing next))
  | ifZero {env e yes} (condition : Derivation (.expression env e 0)) :
      Derivation (.statement env (.ite e yes none) (.continuing env))
  | ifElse {env e yes no result}
      (condition : Derivation (.expression env e 0))
      (branch : Derivation (.statement env no result)) :
      Derivation (.statement env (.ite e yes (some no)) result)
  | ifTrue {env e yes no value result}
      (condition : Derivation (.expression env e value)) (nonzero : value ≠ 0)
      (branch : Derivation (.statement env yes result)) :
      Derivation (.statement env (.ite e yes no) result)
  | whileDone {env e body} (condition : Derivation (.expression env e 0)) :
      Derivation (.statement env (.whileLoop e body) (.continuing env))
  | whileReturn {env e body test value}
      (condition : Derivation (.expression env e test)) (nonzero : test ≠ 0)
      (bodyRun : Derivation (.statement env body (.returned value))) :
      Derivation (.statement env (.whileLoop e body) (.returned value))
  | whileNext {env e body test next result}
      (condition : Derivation (.expression env e test)) (nonzero : test ≠ 0)
      (bodyRun : Derivation (.statement env body (.continuing next)))
      (rest : Derivation (.statement next (.whileLoop e body) result)) :
      Derivation (.statement env (.whileLoop e body) result)
  | returnValue {env e value} (run : Derivation (.expression env e value)) :
      Derivation (.statement env (.returnValue (some e)) (.returned value))
  | seqNil {env} : Derivation (.sequence env [] (.continuing env))
  | seqReturn {env s ss value}
      (run : Derivation (.statement env s (.returned value))) :
      Derivation (.sequence env (s::ss) (.returned value))
  | seqNext {env s ss next result}
      (first : Derivation (.statement env s (.continuing next)))
      (rest : Derivation (.sequence next ss result)) :
      Derivation (.sequence env (s::ss) result)
  | function {name values f value}
      (resolve : functions.find? (fun t => t.name == name) = some f)
      (resultType : f.result = .u64) (arity : f.parameters.length = values.length)
      (parameterTypes : f.parameters.all (fun p => p.1 == .u64) = true)
      (body : Derivation (.statement (List.zip (f.parameters.map Prod.snd) values)
        f.body (.returned value))) (safe : checked value = some value) :
      Derivation (.function name values value)

theorem realizes_mono {j : Judgment} {f g : Nat} (le : f ≤ g)
    (run : Realizes f j) : Realizes g j := by
  cases j with
  | expression env e value => exact expr_mono le env e value run
  | arguments env es values => exact args_mono le env es values run
  | statement env s result => exact stmt_mono le env s result run
  | sequence env ss result => exact items_mono le env ss result run
  | function name values value => exact call_mono le name values value run

theorem commonFuel {j k : Judgment}
    (left : ∃ fuel, Realizes fuel j) (right : ∃ fuel, Realizes fuel k) :
    ∃ fuel, Realizes fuel j ∧ Realizes fuel k := by
  obtain ⟨f,hf⟩ := left
  obtain ⟨g,hg⟩ := right
  exact ⟨max f g,realizes_mono (Nat.le_max_left f g) hf,
    realizes_mono (Nat.le_max_right f g) hg⟩

theorem commonFuelThree {j k l : Judgment}
    (a : ∃ fuel, Realizes fuel j) (b : ∃ fuel, Realizes fuel k)
    (c : ∃ fuel, Realizes fuel l) :
    ∃ fuel, Realizes fuel j ∧ Realizes fuel k ∧ Realizes fuel l := by
  obtain ⟨f,hf,hg⟩ := commonFuel a b
  obtain ⟨g,hg'⟩ := c
  exact ⟨max f g,realizes_mono (Nat.le_max_left f g) hf,
    realizes_mono (Nat.le_max_left f g) hg,
    realizes_mono (Nat.le_max_right f g) hg'⟩

/-- Every finite derivation executes in the ORIGINAL fuel interpreter. In particular,
there is no external function-correctness premise or application-name recognizer. -/
theorem derivation_adequate {j : Judgment} (proof : Derivation j) :
    ∃ fuel, Realizes fuel j := by
  induction proof with
  | literal safe => exact ⟨1,safe⟩
  | «variable» found => exact ⟨1,found⟩
  | paren _ ih =>
    obtain ⟨fuel,run⟩ := ih
    simp only [Realizes] at *
    exact ⟨fuel+1,run⟩
  | castU64 _ ih =>
    obtain ⟨fuel,run⟩ := ih
    simp only [Realizes] at *
    exact ⟨fuel+1,run⟩
  | castULL _ ih =>
    obtain ⟨fuel,run⟩ := ih
    simp only [Realizes] at *
    exact ⟨fuel+1,run⟩
  | binary _ _ operation ihLeft ihRight =>
    obtain ⟨fuel,left,right⟩ := commonFuel ihLeft ihRight
    simp only [Realizes] at *
    exact ⟨fuel+1,by simpa only [Realizes,expr,left,right,Option.bind_eq_bind,Option.bind_some] using operation⟩
  | exprCall _ _ ihArgs ihFunction =>
    obtain ⟨fuel,arguments,function⟩ := commonFuel ihArgs ihFunction
    simp only [Realizes] at *
    exact ⟨fuel+1,by simpa only [Realizes,expr,arguments,Option.bind_eq_bind,Option.bind_some] using function⟩
  | argsNil => exact ⟨1,rfl⟩
  | argsCons _ _ ihFirst ihRest =>
    obtain ⟨fuel,first,rest⟩ := commonFuel ihFirst ihRest
    simp only [Realizes] at *
    exact ⟨fuel+1,by simp only [Realizes,args,first,rest,Option.bind_eq_bind,Option.bind_some,pure]⟩
  | block _ ih =>
    obtain ⟨fuel,run⟩ := ih
    simp only [Realizes] at *
    exact ⟨fuel+1,by simp only [Realizes,stmt,run,Option.map_eq_map,Option.map_some]⟩
  | declare _ ih =>
    obtain ⟨fuel,run⟩ := ih
    simp only [Realizes] at *
    exact ⟨fuel+1,by simp only [Realizes,stmt,run,Option.bind_eq_bind,Option.bind_some,pure]⟩
  | assign _ write ih =>
    obtain ⟨fuel,run⟩ := ih
    simp only [Realizes] at *
    exact ⟨fuel+1,by simp only [Realizes,stmt,run,write,Option.bind_eq_bind,Option.bind_some,pure]⟩
  | ifZero _ ih =>
    obtain ⟨fuel,run⟩ := ih
    simp only [Realizes] at *
    exact ⟨fuel+1,by simp only [Realizes,stmt,run,Option.bind_eq_bind,Option.bind_some,ite_true,pure]⟩
  | ifElse _ _ ihCondition ihBranch =>
    obtain ⟨fuel,condition,branch⟩ := commonFuel ihCondition ihBranch
    simp only [Realizes] at *
    exact ⟨fuel+1,by simpa only [Realizes,stmt,condition,Option.bind_eq_bind,Option.bind_some,ite_true] using branch⟩
  | ifTrue _ nonzero _ ihCondition ihBranch =>
    obtain ⟨fuel,condition,branch⟩ := commonFuel ihCondition ihBranch
    simp only [Realizes] at *
    exact ⟨fuel+1,by simpa only [Realizes,stmt,condition,Option.bind_eq_bind,Option.bind_some,nonzero,ite_false] using branch⟩
  | whileDone _ ih =>
    obtain ⟨fuel,run⟩ := ih
    simp only [Realizes] at *
    exact ⟨fuel+1,by simp only [Realizes,stmt,run,Option.bind_eq_bind,Option.bind_some,ite_true,pure]⟩
  | whileReturn _ nonzero _ ihCondition ihBody =>
    obtain ⟨fuel,condition,body⟩ := commonFuel ihCondition ihBody
    simp only [Realizes] at *
    exact ⟨fuel+1,by simp only [Realizes,stmt,condition,Option.bind_eq_bind,Option.bind_some,nonzero,ite_false,body,pure]⟩
  | whileNext _ nonzero _ _ ihCondition ihBody ihRest =>
    obtain ⟨fuel,condition,body,rest⟩ := commonFuelThree ihCondition ihBody ihRest
    simp only [Realizes] at *
    exact ⟨fuel+1,by simpa only [Realizes,stmt,condition,Option.bind_eq_bind,Option.bind_some,nonzero,ite_false,body] using rest⟩
  | returnValue _ ih =>
    obtain ⟨fuel,run⟩ := ih
    simp only [Realizes] at *
    exact ⟨fuel+1,by simp only [Realizes,stmt,run,Option.bind_eq_bind,Option.bind_some,pure]⟩
  | seqNil => exact ⟨1,rfl⟩
  | seqReturn _ ih =>
    obtain ⟨fuel,run⟩ := ih
    simp only [Realizes] at *
    exact ⟨fuel+1,by simp only [Realizes,items,run,Option.bind_eq_bind,Option.bind_some,pure]⟩
  | seqNext _ _ ihFirst ihRest =>
    obtain ⟨fuel,first,rest⟩ := commonFuel ihFirst ihRest
    simp only [Realizes] at *
    exact ⟨fuel+1,by simpa only [Realizes,items,first,Option.bind_eq_bind,Option.bind_some] using rest⟩
  | function resolve resultType arity parameterTypes _ safe ih =>
    obtain ⟨fuel,body⟩ := ih
    simp only [Realizes] at *
    exact ⟨fuel+1,by simp only [Realizes,call,resolve,Option.bind_eq_bind,Option.bind_some,resultType,
      bne_self_eq_false,Bool.false_eq_true,ite_false,arity,parameterTypes,Bool.not_true,
      body,safe]⟩

#print axioms derivation_adequate
end ButheRepair.MomentPV.Execution
