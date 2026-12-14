import AslClosure.WalkLoop

namespace AslClosure.Ports.Tables.Loop
open BinaryLCM BinaryLCM.ASL Offside Reference
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def separate : Code → Option (Code × Code)
  | .seq a b => do
    if a == .atom ["desc","=","_Mem","[","descaddr2",",","8",",","accdesc","]"] then return (a,b)
    let (front,back) ← separate b
    return (.seq a front,back)
  | _ => none

def prefixPath := (Read.path .step).bind fun p => (separate p).map Prod.fst
def suffixPath := (Read.path .step).bind fun p => (separate p).map Prod.snd
def beforeRead := asl_checked_code% prefixPath
def afterRead := asl_checked_code% suffixPath

def append (p q : Code) : Code := match p with
  | .skip => q
  | .seq a b => .seq a (append b q)
  | other => .seq other q

theorem rejoined : append beforeRead afterRead = Read.code .step := by rfl

def continueWith (svc : Service σ ρ) (q : Code) : Exit σ ρ → Option (Exit σ ρ)
  | .next t => q.run svc t
  | .returned t r => some (.returned t r)

theorem execute_append (p q : Code) (svc : Service σ ρ) (state : σ) :
    (append p q).run svc state = (p.run svc state).bind (continueWith svc q) := by
  induction p generalizing state with
  | skip => rfl
  | seq a b ia ib =>
    change (a.run svc state).bind (continueWith svc (append b q)) =
      ((a.run svc state).bind (continueWith svc b)).bind _
    cases h : a.run svc state with
    | none => rfl
    | some out => cases out with
      | next s => exact ib s
      | returned _ _ => rfl
  | atom | arm | branch | unsupported => rfl

theorem execute_step (s : Entry.Start) (x : Services) (va : Address) (frame middle : State)
    (first : beforeRead.run (service s x va) frame = some (.next middle)) :
    step s x va frame = (do
      let .next out ← afterRead.run (service s x va) middle | none
      return out) := by
  rw [step,Read.parsed]
  simp only [Option.bind_eq_bind,Option.bind_some,← rejoined,execute_append,first]
  rfl

end AslClosure.Ports.Tables.Loop
