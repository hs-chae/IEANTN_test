import EarlyReturn.Behavior
import ASL.PlatformControl

namespace EarlyReturn.Control
open BinaryLCM.ASL.Offside

/-- The platform's primitive supplies the operand value and updated store of a
 named return. An unexpected fallthrough from the primitive stays observable. -/
private def operand (svc : Service σ ρ) (ts : Tokens) (_ : String) (s : σ) : Result σ Unit (Value ρ) :=
  match svc.atom ts s with
  | none => .stop s (.error ())
  | some (.next t) => .stop t (.thrown ())
  | some (.returned t v) => .ok t (.scalar v)

def named (svc : Service σ ρ) (s : σ) (name : String) : Option (Exit σ ρ) :=
  match interpreted (operand svc ["return",name]) s (.single name) with
  | some (.ok t [.scalar v]) => some (.returned t v)
  | some (.stop t (.thrown ())) => some (.next t)
  | _ => none

theorem named_eq (svc : Service σ ρ) (s : σ) (name : String) : named svc s name = svc.atom ["return",name] s := by
  simp only [named,interpreted,bindings.1,Option.bind_some,original,operand]
  cases h : svc.atom ["return",name] s with
  | none => rfl
  | some ex => cases ex <;> rfl

def bind (head : Option (Exit σ ρ)) (suffix : σ → Option (Exit σ ρ)) : Option (Exit σ ρ) := do
  let r ← readLegacy
  let d ← readDDI
  match ← head with
  | .next t => suffix t
  | .returned t v => if r.sequencesStop && d.stop then some (.returned t v) else suffix t

theorem bind_eq (head : Option (Exit σ ρ)) (suffix : σ → Option (Exit σ ρ)) :
    bind head suffix = head.bind (fun ex => match ex with | .next t => suffix t | .returned t v => some (.returned t v)) := by
  cases head with | none => simp [bind,bindings] | some ex => cases ex <;> simp [bind,bindings,legacy,ddi]

private def atom (svc : Service σ ρ) (s : σ) (ts : Tokens) : Option (Exit σ ρ) :=
  match ts with | ["return",name] => named svc s name | _ => svc.atom ts s

private theorem atom_eq (svc : Service σ ρ) (s : σ) (ts : Tokens) : atom svc s ts = svc.atom ts s := by
  unfold atom; split <;> simp [named_eq]

def run (svc : Service σ ρ) (s : σ) : Code → Option (Exit σ ρ)
  | .skip => some (.next s)
  | .unsupported _ => none
  | .atom ts => atom svc s ts
  | .seq p q => bind (run svc s p) (fun t => run svc t q)
  | .branch g y n => do if ← svc.condition g s then run svc s y else run svc s n
  | .arm e pat y n => do if ← svc.matches e pat s then run svc s y else run svc s n

theorem agrees (svc : Service σ ρ) (s : σ) (code : Code) : run svc s code = Code.run svc s code := by
  induction code generalizing s with
  | skip | unsupported => rfl
  | atom ts => exact atom_eq svc s ts
  | seq p q ih ik => simp only [run,Code.run,bind_eq,ih,ik]; rfl
  | branch g y n ih ik => simp only [run,Code.run,ih,ik]
  | arm e pat y n ih ik => simp only [run,Code.run,ih,ik]

theorem function_eq : @run = @Code.run := by funext σ ρ svc s p; exact agrees svc s p

end EarlyReturn.Control
