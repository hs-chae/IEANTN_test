import ASL.PlatformControl
import ASLLang.ClauseSource

namespace BinaryLCM.LanguageReference.ACL
open BinaryLCM.ASL.Offside
open BinaryLCM.LanguageReference.ControlInput

/-- Parse the complete selected ACL2 clause. A question mark binds one source token.
No suffix, missing premise or changed binder can be silently discarded. -/
def captures : List String → List String → Option (List String)
  | [], [] => some []
  | p :: ps, x :: xs => do
    let rest ← captures ps xs
    if p == "?" then return x :: rest
    guard (p == x)
    return rest
  | _, _ => none

private def words (s : String) := (s.toList.splitOn ' ').map String.ofList
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

structure Rules where
  firstLeft : Bool
  secondLeft : Bool
  whenTrue : Bool
  whenFalse : Bool
  deriving DecidableEq, Repr

private def side (left right name : String) : Option Bool :=
  if name == left then some true else if name == right then some false else none

structure Clauses where
  passClause : List String := passWords
  seqClause : List String := seqWords
  condClause : List String := condWords
  blockClause : List String := blockWords
  pushClause : List String := pushWords
  popClause : List String := popWords
  binderClause : List String := bindSeqWords
  tailClause : List String := tailcallWords

/-- Typed, deterministic projection of selected ACL2 b* terms. The text of a
diagnostic is erased. The code, return binder, branch inputs and lexical-scope
operations remain checked. Source-only licenses and full input pins are in REFERENCE.md. -/
def compile (src : Clauses) : Option Rules := do
  let [] ← captures (words "( evo_normal ( continuing env ) )") src.passClause | none
  let [f,s] ← captures (words "( b* ( ( ( evs env ) ( eval_stmt env ? ) ) ) ( evtailcall ( eval_stmt env ? ) ) )") src.seqClause | none
  let [_,t,e] ← captures (words "( b* ( ( ( evoo ( expr_result test ) ) ( eval_expr env s.test ) ) ( ( evo testval ) ( val-case test.val :v_bool ( ev_normal test.val.val ) :otherwise ( ev_error ? s.test ( list pos ) ) ) ) ( next ( if testval ? ? ) ) ) ( evtailcall ( eval_block test.env next ) ) )") src.condClause | none
  let [] ← captures (words "( defmacro evtailcall ( x ) x )") src.tailClause | none
  let [] ← captures (words "` ( b* ( ( ( mv ( evo cflow ) orac ) , ( car acl2::forms ) ) ) ( control_flow_state-case cflow :returning ( evo_normal ( mbe :logic ( returning cflow.vals cflow.env ) :exec cflow ) ) :continuing ( b* , ( and ( not ( eq ( car acl2::args ) '& ) ) ` ( ( , ( car acl2::args ) cflow.env ) ) ) ,acl2::rest-expr ) ) )") src.binderClause | none
  let [] ← captures (words "( b* ( ( env ( push_scope env ) ) ( ( evbind stmtres ) ( eval_stmt env x ) ) ) ( eval_result-case stmtres :ev_normal ( control_flow_state-case stmtres.res :returning ( evo_normal stmtres.res ) :continuing ( evo_normal ( continuing ( pop_scope stmtres.res.env ) ) ) ) :ev_throwing ( evo_throwing stmtres.throwdata ( pop_scope stmtres.env ) stmtres.backtrace ) :otherwise ( evo-return stmtres ) ) )") src.blockClause | none
  let [] ← captures (words "( b* ( ( ( env env ) ) ( ( local-env env.local ) ) ) ( change-env env :local ( change-local-env env.local :storage ( cons nil env.local.storage ) ) ) )") src.pushClause | none
  let [] ← captures (words "( b* ( ( ( env env ) ) ( ( local-env env.local ) ) ) ( change-env env :local ( change-local-env env.local :storage ( cdr env.local.storage ) ) ) )") src.popClause | none
  return ⟨← side "s.first" "s.second" f, ← side "s.first" "s.second" s,
           ← side "s.then" "s.else" t, ← side "s.then" "s.else" e⟩

def standard : Rules := ⟨true,false,true,false⟩
theorem compiled_expected : compile {} = some standard := by decide +kernel

def ofView (v : LanguageReference.Lisp.View) : Clauses :=
  ⟨v.passClause,v.seqClause,v.condClause,v.blockClause,v.pushClause,v.popClause,
   v.binderClause,v.tailClause⟩

/-- The executing rulebook reads and selects the actual upstream definitions. -/
def loadedRules : Option Rules := LanguageReference.Lisp.release.bind (fun v => compile (ofView v))

private theorem expected_view : ofView LanguageReference.Lisp.expected = {} := rfl

private theorem transferRules {α β γ} (select : Option α) (v : α) (convert : α → β)
    (canonical : β) (compiler : β → Option γ) (result : γ)
    (hs : select = some v) (hv : convert v = canonical)
    (hc : compiler canonical = some result) :
    select.bind (fun a => compiler (convert a)) = some result := by
  subst select
  change compiler (convert v) = some result
  rw [hv,hc]

theorem lookup_rules : loadedRules = some standard :=
  @transferRules LanguageReference.Lisp.View Clauses Rules LanguageReference.Lisp.release
    LanguageReference.Lisp.expected ofView {} compile standard LanguageReference.Lisp.selected
    expected_view compiled_expected

attribute [irreducible] loadedRules

inductive Test
  | boolean (expr : Tokens)
  | pattern (expr pat : Tokens)

inductive Stmt
  | pass
  | leaf (expr : Tokens)
  | seq (first second : Stmt)
  | cond (test : Test) (yes no : Stmt)
  | error

/-- Legacy ordered case arms in this IR have side-effect-free selector reads.
The service for a match must compare the same selector value on fallthrough. -/
def lower : Code → Stmt
  | .skip => .pass
  | .unsupported _ => .error
  | .atom ts => .leaf ts
  | .seq p q => .seq (lower p) (lower q)
  | .branch t y n => .cond (.boolean t) (lower y) (lower n)
  | .arm e p y n => .cond (.pattern e p) (lower y) (lower n)

inductive Outcome (σ ρ : Type)
  | continuing (s : σ)
  | returning (s : σ) (value : ρ)
  | throwing (s : σ)
  | error
  deriving DecidableEq, Repr

structure Interface (σ ρ : Type) where
  guardValue : σ → Test → Option (Bool × σ)
  leaf : σ → Tokens → Outcome σ ρ
  push : σ → σ
  pop : σ → σ

def blockOut (pop : σ → σ) : Outcome σ ρ → Outcome σ ρ
  | .continuing s => .continuing (pop s)
  | .returning s v => .returning s v
  | .throwing s => .throwing (pop s)
  | .error => .error

def eval (r : Rules) (i : Interface σ ρ) : Stmt → σ → Outcome σ ρ
  | .pass, s => .continuing s
  | .leaf ts, s => i.leaf s ts
  | .error, _ => .error
  | .seq p q, s =>
    match (if r.firstLeft then eval r i p s else eval r i q s) with
    | .continuing t => if r.secondLeft then eval r i p t else eval r i q t
    | .returning t v => .returning t v
    | .throwing t => .throwing t
    | .error => .error
  | .cond test y n, s =>
    match i.guardValue s test with
    | none => .error
    | some (b,t) =>
      blockOut i.pop (if (if b then r.whenTrue else r.whenFalse)
        then eval r i y (i.push t) else eval r i n (i.push t))

def liftExit : Option (Exit σ ρ) → Outcome σ ρ
  | none => .error
  | some (.next s) => .continuing s
  | some (.returned s x) => .returning s x

def observe : Outcome σ ρ → Option (Exit σ ρ)
  | .continuing s => some (.next s)
  | .returning s x => some (.returned s x)
  | _ => none

/-- External leaf services manipulate resolved storage locations. Allocate fresh
block frames separately, so that entering/leaving a block never rolls back a
write to an outer location. Local declarations/typing are a separate obligation. -/
structure Framed (σ : Type) where
  store : σ
  locals : List (List String)

def adapter (svc : Service σ ρ) : Interface (Framed σ) ρ where
  guardValue s test := do
    let b ← match test with
      | .boolean e => svc.condition e s.store
      | .pattern e p => svc.matches e p s.store
    return (b,s)
  leaf s ts := match svc.atom ts s.store with
    | some (.next a) => .continuing { s with store := a }
    | some (.returned a x) => .returning { s with store := a } x
    | none => .error
  push s := {s with locals := [] :: s.locals}
  pop s := {s with locals := s.locals.tail}

def project : Outcome (Framed σ) ρ → Outcome σ ρ
  | .continuing s => .continuing s.store
  | .returning s x => .returning s.store x
  | .throwing s => .throwing s.store
  | .error => .error

private theorem forgetBlock (svc : Service σ ρ) (v : Outcome (Framed σ) ρ) :
    project (blockOut (adapter svc).pop v) = project v := by cases v <;> rfl

theorem legacy_compatibility (svc : Service σ ρ) (p : Code) (s : Framed σ) :
    project (eval standard (adapter svc) (lower p) s) = liftExit (p.run svc s.store) := by
  induction p generalizing s with
  | skip => rfl
  | unsupported => rfl
  | atom ts =>
    simp only [eval, lower, adapter, Code.run]
    cases h : svc.atom ts s.store with
    | none => rfl
    | some x => cases x <;> rfl
  | seq p q hp hq =>
    simp only [lower,eval,show standard.firstLeft = true from rfl,
      show standard.secondLeft = false from rfl,Bool.false_eq_true, ↓reduceIte]
    have eqp := hp s
    cases h : p.run svc s.store with
    | none =>
      rw [h] at eqp
      cases a : eval standard (adapter svc) (lower p) s <;> simp [a,project,liftExit] at eqp
      simp [Code.run,h,liftExit,project]
    | some ex =>
      cases ex with
      | next t =>
        rw [h] at eqp
        cases a : eval standard (adapter svc) (lower p) s <;> simp [a,project,liftExit] at eqp
        rename_i f
        simpa [Code.run,h,eqp] using hq f
      | returned t r =>
        rw [h] at eqp
        cases a : eval standard (adapter svc) (lower p) s <;> simp [a,project,liftExit] at eqp
        simp [Code.run,h,liftExit,project,eqp.1,eqp.2]
  | branch t y n hy hn =>
    simp only [lower,eval,Code.run]
    rw [show (adapter svc).guardValue s (.boolean t) = (svc.condition t s.store).bind (fun b => some (b,s)) from rfl]
    cases h : svc.condition t s.store with
    | none => rfl
    | some b =>
      cases b <;> simp only [standard,bind,Option.bind, Bool.false_eq_true, ↓reduceIte, forgetBlock]
      · exact hn _
      · exact hy _
  | arm e p y n hy hn =>
    simp only [lower,eval,Code.run]
    rw [show (adapter svc).guardValue s (.pattern e p) = (svc.matches e p s.store).bind (fun b => some (b,s)) from rfl]
    cases h : svc.matches e p s.store with
    | none => rfl
    | some b =>
      cases b <;> simp only [standard,bind,Option.bind, Bool.false_eq_true, ↓reduceIte, forgetBlock]
      · exact hn _
      · exact hy _

def run (svc : Service σ ρ) (s : σ) (p : Code) : Option (Exit σ ρ) := do
  let rules ← loadedRules
  return ← observe (project (eval rules (adapter svc) (lower p) ⟨s,[]⟩))

theorem run_eq (svc : Service σ ρ) (s : σ) (p : Code) : run svc s p = p.run svc s := by
  unfold run
  rw [lookup_rules]
  change observe (project (eval standard (adapter svc) (lower p) ⟨s,[]⟩)) = _
  rw [legacy_compatibility]
  cases p.run svc s with
  | none => rfl
  | some x => cases x <;> rfl

end BinaryLCM.LanguageReference.ACL
