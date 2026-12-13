import ASL.PlatformRegisters
import ASL.PlatformConfiguration

/-! Branch helper closure in the selected EL0 / AArch64 EL1 translation
    regime. Instruction address tagging and pointer authentication are disabled.
    The implementation-defined branch hint records its kind as an event and has
    no functional effect. -/
namespace BinaryLCM.ASL.Platform
open Offside
open BinaryLCM.Reference

private structure TopVars where
  regime : Option Nat := none
  tbi : Option Bool := none

private def topService (high : Bool) : Service TopVars Nat where
  condition ts l := do
    match ts with
    | ["ELUsingAArch32","(","regime",")"] =>
      guard (l.regime == some 1)
      Configuration.boolResult .el32 {el := 1}
    | ["HavePACExt","(",")"] => Configuration.boolResult .pac
    | _ => none
  «matches» e pat l := do
    guard (e == ["regime"])
    let [name] := pat | none
    let el ← match name with | "EL1" => some 1 | "EL2" => some 2 | "EL3" => some 3 | _ => none
    pure ((← l.regime) == el)
  atom ts l := do
    match ts with
    | ["assert","HaveEL","(","el",")"] => do guard (← Configuration.boolResult .haveEL {el := 0}); pure (.next l)
    | ["regime","=","S1TranslationRegime","(","el",")"] => do
      let .level n ← Configuration.call Configuration.userPE 12 .regime {el := 0} | none
      pure (.next {l with regime := some n})
    | ["tbi","=","(","if","address","<","55",">","=","=","'1'","then","TCR_EL1.TBI1",
       "else","TCR_EL1.TBI0",")"] =>
      let tbi1 := Configuration.userPE.tbi1; let tbi0 := Configuration.userPE.tbi0
      pure (.next {l with tbi := some (if high then tbi1 else tbi0)})
    | ["return","(","if","tbi","=","=","'1'","&","&","(","!","HavePACExt","(",")","|","|",
       "tbid","=","=","'0'","|","|","!","IsInstr",")","then",yes,"else",no,")"] =>
      let tbi ← l.tbi
      let havePAC ← Configuration.boolResult .pac
      if tbi && !havePAC then pure (.returned l (← Lexer.decimal yes))
      else pure (.returned l (← Lexer.decimal no))
    | _ => none

def addrTop (a : Address) : Option Nat := do
  let p ← addrTopPath
  let .returned _ n ← p.run (topService (a.getLsbD 55)) {} | none
  pure n

theorem addrTop_eq (a : Address) : addrTop a = some 63 := by
  rw [addrTop,addrTop_parsed]
  cases a.getLsbD 55 <;> rfl

private structure BranchAddrVars where
  msbit : Option Nat := none

private def addrService (addr : Address) (getTop : Address → Option Nat) : Service BranchAddrVars Address where
  condition ts l := do
    match ts with
    | ["msbit","=","=",n] => return (← l.msbit) == (← Lexer.decimal n)
    | _ => none
  «matches» _ _ _ := none
  atom ts l := do
    match ts with
    | ["assert","!","UsingAArch32","(",")"] => do guard (!(← Configuration.boolResult .using32)); pure (.next l)
    | ["msbit","=","AddrTop","(","vaddress",",","TRUE",",","PSTATE.EL",")"] =>
      return .next {msbit := some (← getTop addr)}
    | ["return","vaddress"] => return .returned l addr
    | _ => none

def branchAddress (a : Address) : Option Address := do
  let p ← branchAddrPath
  let .returned _ v ← p.run (addrService a addrTop) {} | none
  pure v

theorem branchAddress_eq (a : Address) : branchAddress a = some a := by
  rw [branchAddress,branchAddr_parsed]
  have ht : addrTop = fun _ => some 63 := funext addrTop_eq
  rw [ht]
  rfl

inductive Hint | direct | ret deriving DecidableEq, Repr

structure BranchEffects where
  state : State
  hint : Option Hint := none

private def branchService (target : Address) (kind : Hint) (getAddr : Address → Option Address) :
    Service BranchEffects Unit where
  condition ts _ := do
    match ts with
    | ["N","=","=",n] => return 64 == (← Lexer.decimal n)
    | _ => none
  «matches» _ _ _ := none
  atom ts e := do
    match ts with
    | ["Hint_Branch","(","branch_type",")"] => return .next { e with hint := some kind }
    | ["assert","N","=","=",n,"&","&","!","UsingAArch32","(",")"] =>
      guard (64 == (← Lexer.decimal n) && !(← Configuration.boolResult .using32)); return .next e
    | ["_PC","=","AArch64.BranchAddr","(","target","<","63",":","0",">",")"] =>
      return .next { e with state := e.state.setPC (← getAddr (target.extractLsb' 0 64)) }
    | ["return"] => return .returned e ()
    | _ => none

def branchEvents (s : State) (target : Address) (kind : Hint) : Option BranchEffects := do
  let p ← branchToPath
  let .returned e _ ← p.run (branchService target kind branchAddress) ⟨s,none⟩ | none
  pure e

def branchTo (s : State) (target : Address) (kind : Hint) : Option State :=
  (branchEvents s target kind).map BranchEffects.state

theorem branchEvents_eq (s : State) (target : Address) (kind : Hint) :
    branchEvents s target kind = some ⟨s.setPC target,some kind⟩ := by
  rw [branchEvents,branchTo_parsed]
  have hb : branchAddress = fun a => some a := funext branchAddress_eq
  rw [hb]
  change some (BranchEffects.mk (s.setPC (target.extractLsb' 0 64)) (some kind)) = _
  rw [BitVec.extractLsb'_eq_self]

theorem branchTo_eq (s : State) (target : Address) (kind : Hint) :
    branchTo s target kind = some (s.setPC target) := by rw [branchTo,branchEvents_eq]; rfl

end BinaryLCM.ASL.Platform
