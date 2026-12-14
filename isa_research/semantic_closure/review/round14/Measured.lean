import ISAIndependent.Application
import Lean

namespace RoundFourteen
open FreshA64 FreshA64.Application

inductive Site where
  | bound | test | guard
  deriving DecidableEq, BEq, Repr, Inhabited

structure Event where
  site : Site
  numerator : Word
  denominator : Word
  deriving DecidableEq, BEq, Repr, Inhabited

def emit (s : State) : List Event :=
  if s.pc == 0x40003c then [⟨.bound,s.regs 11,s.regs 2⟩] else
  if s.pc == 0x400054 then [⟨.test,s.regs 11,s.regs 12⟩] else
  if s.pc == 0x400064 then [⟨.guard,s.regs 11,s.regs 12⟩] else []

/-- Every edge is a genuine fetched and permission-checked instruction. -/
inductive Walk : List Event → State → State → Prop where
  | refl (s) : Walk [] s s
  | cons {s t u log} (live : s.pc ≠ stop) (next : step s = some t)
      (checked : ∀ m, MappingOK m → stepIn m s = some t)
      (tail : Walk log t u) : Walk (emit s ++ log) s u

theorem Walk.trans {s t u l r} (h : Walk l s t) (g : Walk r t u) :
    Walk (l++r) s u := by
  induction h with
  | refl => exact g
  | cons live next checked _ ih =>
    rw [List.append_assoc]
    exact .cons live next checked (ih g)

private theorem certifySite (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m)
    (k : Fin 41) (i : Instr) (t : State)
    (live : base + (4*k.val).toUInt64 ≠ stop)
    (al : (base + (4*k.val).toUInt64).toNat % 4 = 0)
    (dec : decode words[k.val]! = some i)
    (access : ∀ p, MappingOK p → storePermitted p
      (eval i (base+(4*k.val).toUInt64) (r.file o.regs) o.sp f).store = true)
    (e : some (exec i (view o (base+(4*k.val).toUInt64) r f m)) = some t) :
    Walk (emit (view o (base+(4*k.val).toUInt64) r f m))
      (view o (base+(4*k.val).toUInt64) r f m) t := by
  have hs : step (view o (base+(4*k.val).toUInt64) r f m) =
      some (exec i (view o (base+(4*k.val).toUInt64) r f m)) := by
    unfold step
    simp only [view, al, bne_self_eq_false, Bool.false_eq_true, ite_false, c k, dec]
    rfl
  rewrite [← List.append_nil (emit _)]
  refine .cons live (hs.trans e) ?_ (.refl _)
  intro p ok
  refine (stepIn_of_decode p (view o (base+(4*k.val).toUInt64) r f m) i al (ok.fetch k) ?_ (access p ok)).trans e
  change decode (fetch m (base + (4*k.val).toUInt64)) = some i
  rw [c k,dec]

open Lean Meta Elab Command
/- Reuse the checked operand, permission and state equalities already present
    in all 41 one-step proofs. The kernel checks each newly assembled theorem. -/
run_cmd liftTermElabM do
  for i in [0:41] do
    let nm := Name.mkSimple s!"ins{i}"
    let old ← getConstInfo (`FreshA64.Application ++ nm)
    let some proof := old.value? true | throwError "missing instruction proof {nm}"
    let value ← lambdaTelescope proof fun xs body => do
      unless body.getAppFn.constName?.any (·.getString! == "sitePath") &&
          body.getAppArgs.size == 13 do throwError "unexpected instruction proof {nm}"
      mkLambdaFVars xs (mkAppN (mkConst ``certifySite) body.getAppArgs)
    let type ← forallTelescope old.type fun xs body => do
      let #[a,b] := body.getAppArgs | throwError "unexpected endpoints {nm}"
      let r := xs[1]!
      let numerator := mkApp (mkConst ``Regs.candidate) r
      let divisor := mkApp (mkConst ``Regs.divisor) r
      let site := if i == 15 then some ``Site.bound else if i == 21 then some ``Site.test
        else if i == 25 then some ``Site.guard else none
      let elts ← match site with
        | none => pure []
        | some tag => do
          let den ← if i == 15 then mkNumeral (mkConst ``UInt64) 125 else pure divisor
          pure [mkApp3 (mkConst ``Event.mk) (mkConst tag) numerator den]
      let log ← mkListLit (mkConst ``Event) elts
      mkForallFVars xs (mkApp3 (mkConst ``Walk) log a b)
    addDecl (.thmDecl {
      name := `RoundFourteen ++ nm
      levelParams := []
      type := type
      value := value })

end RoundFourteen
