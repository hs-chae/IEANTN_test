import ASL.PlatformBranch
import ASL.Relation
import ASL.DecodeParameters

namespace BinaryLCM.ASL.Platform
open Offside BinaryLCM.Reference

def numParam (env : Local.Env) (name : String) : Option Nat := do
  let .num n ← env.lookup name | none
  pure n

def flagParam (env : Local.Env) (name : String) : Option Bool := do
  let .flag b ← env.lookup name | none
  pure b

def enumParam (env : Local.Env) (name : String) : Option String := do
  let .enum x ← env.lookup name | none
  pure x

def regParam (env : Local.Env) (name : String) : Option Register := do
  let n ← numParam env name
  guard (n < 32)
  pure (BitVec.ofNat 5 n)

structure ReturnFrame where
  arch : State
  target : Option Address := none
  authThenBranch : Option Bool := none
  btypeNext : BitVec 2

private def retSvc (env : Local.Env)
    (getX : State → Register → Option Address)
    (jump : State → Address → Hint → Option State) : Service ReturnFrame Unit where
  condition ts _ := do
    match ts with
    | ["pac"] => flagParam env "pac"
    | ["branch_type","=","=",name] => return (← enumParam env "branch_type") == name
    | _ => none
  «matches» ts pat _ := do
    let ["branch_type"] := ts | none
    let [which] := pat | none
    return (← enumParam env "branch_type") == which
  atom ts fr := do
    match ts with
    | ["bits","(","64",")","target","=","X","[","n","]"] =>
      return .next { fr with target := some (← getX fr.arch (← regParam env "n")) }
    | ["boolean","auth_then_branch","=","TRUE"] => return .next { fr with authThenBranch := some true }
    | ["BTypeNext","=",bits] =>
      let (w,v) ← Lexer.literal bits
      guard (w == 2)
      return .next { fr with btypeNext := BitVec.ofNat 2 v }
    | ["BranchTo","(","target",",","branch_type",")"] =>
      let kind ← enumParam env "branch_type"
      guard (kind == "BranchType_RET")
      return .next { fr with arch := ← jump fr.arch (← fr.target) .ret }
    | _ => none

def retEvents (env : Local.Env) (s : State) (bt : BitVec 2) : Option ReturnFrame := do
  let p ← retPath
  let .next t ← p.run (retSvc env (fun a r => readRegister a r 64) branchTo)
    { arch := s, btypeNext := bt } | none
  pure t

def runRET (env : Local.Env) (s : State) : Option State :=
  (retEvents env s 0).map ReturnFrame.arch

theorem retEvents_40 (s : State) (bt : BitVec 2) :
    retEvents (Local.frozenEnv 40) s bt =
      some ⟨s.setPC (s.readX 30),some (s.readX 30),some true,0⟩ := by
  rw [retEvents,ret_parsed]
  have hx : (fun a r => readRegister a r 64) = (fun a r => some (a.readX r)) :=
    funext fun s => funext (readRegister64_eq s)
  have hb : branchTo = (fun a target _ => some (a.setPC target)) :=
    funext fun s => funext fun t => funext (branchTo_eq s t)
  rw [hx,hb]
  rfl

theorem runRET_40 (s : State) :
    runRET (Local.frozenEnv 40) s = some (s.setPC (s.readX 30)) := by
  rw [runRET,retEvents_40]; rfl

theorem ret_40_project (s : BinaryLCM.Cpu) :
    runRET (Local.frozenEnv 40) (project s) =
      some (project (Arm64.execInstPure (BinaryLCM.instruction 40) s)) := by
  rw [runRET_40]; rfl

end BinaryLCM.ASL.Platform
