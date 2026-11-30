/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheMomentExecution
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ButheRepair.MomentPV.Execution
open GoldbachDirect

def Refines {α : Type} (a b : Option α) : Prop :=
  ∀ value, a = some value → b = some value

theorem refines_refl {α : Type} (a : Option α) : Refines a a := by
  intro value run
  exact run

theorem refines_none {α : Type} (a : Option α) : Refines none a := by
  intro value impossible
  cases impossible

theorem refines_bind {α β : Type} {a b : Option α} {f g : α → Option β}
    (first : Refines a b) (next : ∀ value, Refines (f value) (g value)) :
    Refines (a.bind f) (b.bind g) := by
  intro value run
  obtain ⟨firstValue, one, rest⟩ := Option.bind_eq_some_iff.mp run
  exact Option.bind_eq_some_iff.mpr ⟨firstValue, first firstValue one,
    next firstValue value rest⟩

theorem refines_map {α β : Type} {a b : Option α} (f : α → β)
    (run : Refines a b) : Refines (f <$> a) (f <$> b) := by
  intro value done
  obtain ⟨firstValue, one, finish⟩ := Option.map_eq_some_iff.mp done
  exact Option.map_eq_some_iff.mpr ⟨firstValue, run firstValue one, finish⟩

theorem refines_reject_if {α : Type} (test : Bool) {a b : Option α}
    (run : Refines a b) : Refines (if test then none else a) (if test then none else b) := by
  cases test with
  | false => exact run
  | true => exact refines_none none

def FuelStep (fuel : Nat) : Prop :=
  (∀ env e, Refines (expr fuel env e) (expr (fuel+1) env e)) ∧
  (∀ env es, Refines (args fuel env es) (args (fuel+1) env es)) ∧
  (∀ env s, Refines (stmt fuel env s) (stmt (fuel+1) env s)) ∧
  (∀ env ss, Refines (items fuel env ss) (items (fuel+1) env ss)) ∧
  (∀ name values, Refines (call fuel name values) (call (fuel+1) name values))

theorem fuel_step (fuel : Nat) : FuelStep fuel := by
  induction fuel with
  | zero =>
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro env e
      exact refines_none _
    · intro env es
      exact refines_none _
    · intro env s
      exact refines_none _
    · intro env ss
      exact refines_none _
    · intro name values
      exact refines_none _
  | succ fuel ih =>
    rcases ih with ⟨ihE,ihA,ihS,ihI,ihC⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro env e
      cases e <;> try exact refines_refl _
      case literal value => cases value <;> exact refines_refl _
      case paren value => exact ihE env value
      case cast type value =>
        cases type <;> try exact refines_none _
        all_goals exact ihE env value
      case binary op left right =>
        exact refines_bind (ihE env left) fun a =>
          refines_bind (ihE env right) fun b => refines_refl (binary op a b)
      case call name arguments =>
        exact refines_bind (ihA env arguments) fun values => ihC name values
    · intro env es
      cases es with
      | nil => exact refines_refl _
      | cons first rest =>
        exact refines_bind (ihE env first) fun value =>
          refines_bind (ihA env rest) fun values => refines_refl (some (value::values))
    · intro env s
      cases s <;> try exact refines_refl _
      case block body =>
        exact refines_map (closeScope env) (ihI env body)
      case declare type name initial =>
        cases type <;> try exact refines_none _
        cases initial with
        | none => exact refines_none _
        | some value =>
          exact refines_bind (ihE env value) fun next =>
            refines_refl (some (Flow.continuing ((name,next)::env)))
      case assign destination value =>
        cases destination <;> try exact refines_none _
        case «variable» name =>
          exact refines_bind (ihE env value) fun next =>
            refines_bind (refines_refl (assign env name next)) fun nextEnv =>
              refines_refl (some (Flow.continuing nextEnv))
      case ite condition yes no =>
        apply refines_bind (ihE env condition)
        intro test
        by_cases zero : test = 0
        · simp only [zero, ite_true]
          cases no with
          | none => exact refines_refl _
          | some other => exact ihS env other
        · simp only [zero, ite_false]
          exact ihS env yes
      case whileLoop condition body =>
        apply refines_bind (ihE env condition)
        intro test
        by_cases zero : test = 0
        · simp only [zero, ite_true]
          exact refines_refl _
        · simp only [zero, ite_false]
          apply refines_bind (ihS env body)
          intro result
          cases result with
          | returned value => exact refines_refl _
          | continuing next => exact ihS next (.whileLoop condition body)
      case returnValue result =>
        cases result with
        | none => exact refines_none _
        | some value =>
          exact refines_bind (ihE env value) fun result =>
            refines_refl (some (Flow.returned result))
    · intro env ss
      cases ss with
      | nil => exact refines_refl _
      | cons first rest =>
        apply refines_bind (ihS env first)
        intro result
        cases result with
        | returned value => exact refines_refl _
        | continuing next => exact ihI next rest
    · intro name values
      apply refines_bind (refines_refl (functions.find? (fun f => f.name == name)))
      intro function
      apply refines_reject_if (function.result != .u64)
      apply refines_reject_if (function.parameters.length != values.length)
      apply refines_reject_if (!(function.parameters.all fun p => p.1 == .u64))
      apply refines_bind (ihS (List.zip (function.parameters.map Prod.snd) values) function.body)
      intro result
      cases result <;> exact refines_refl _

theorem refines_of_steps {α : Type} (F : Nat → Option α)
    (step : ∀ k, Refines (F k) (F (k+1))) {f g : Nat} (le : f ≤ g) :
    Refines (F f) (F g) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction k with
  | zero => simpa using refines_refl (F f)
  | succ k ih =>
    intro value run
    have next := step (f+k) value (ih value run)
    simpa only [Nat.add_assoc] using next

theorem expr_mono {f g : Nat} (le : f ≤ g) (env : Env) (e : Expr) :
    Refines (expr f env e) (expr g env e) :=
  refines_of_steps (fun k => expr k env e) (fun k => (fuel_step k).1 env e) le

theorem args_mono {f g : Nat} (le : f ≤ g) (env : Env) (es : List Expr) :
    Refines (args f env es) (args g env es) :=
  refines_of_steps (fun k => args k env es) (fun k => (fuel_step k).2.1 env es) le

theorem stmt_mono {f g : Nat} (le : f ≤ g) (env : Env) (s : Stmt) :
    Refines (stmt f env s) (stmt g env s) :=
  refines_of_steps (fun k => stmt k env s) (fun k => (fuel_step k).2.2.1 env s) le

theorem items_mono {f g : Nat} (le : f ≤ g) (env : Env) (ss : List Stmt) :
    Refines (items f env ss) (items g env ss) :=
  refines_of_steps (fun k => items k env ss) (fun k => (fuel_step k).2.2.2.1 env ss) le

theorem call_mono {f g : Nat} (le : f ≤ g) (name : String) (values : List Nat) :
    Refines (call f name values) (call g name values) :=
  refines_of_steps (fun k => call k name values)
    (fun k => (fuel_step k).2.2.2.2 name values) le

#print axioms fuel_step
#print axioms expr_mono
#print axioms args_mono
#print axioms stmt_mono
#print axioms items_mono
#print axioms call_mono
end ButheRepair.MomentPV.Execution
