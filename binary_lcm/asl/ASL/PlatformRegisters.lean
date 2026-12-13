import ASL.PlatformHelperSyntax
import ASL.Architecture
import ASL.StaticHelpers

namespace BinaryLCM.ASL.Platform
open Offside
open BinaryLCM.Reference

private def integerSet : Tokens → Option (List Nat)
  | ["{",a,",",b,"}"] => return [← Lexer.decimal a,← Lexer.decimal b]
  | ["{",a,",",b,",",c,",",d,"}"] => return [← Lexer.decimal a,← Lexer.decimal b,← Lexer.decimal c,← Lexer.decimal d]
  | _ => none

private def regGuard (n : Register) (width : Nat) : Tokens → Option Bool
  | ["n","!", "=", x] => return n.toNat != (← Lexer.decimal x)
  | ["n",">","=",lo,"&","&","n","<","=",hi] =>
    do let a ← Lexer.decimal lo; let b ← Lexer.decimal hi; pure (decide (a ≤ n.toNat) && decide (n.toNat ≤ b))
  | "width" :: "IN" :: set => return (← integerSet set).contains width
  | _ => none

/-- Values are kept in 64-bit carriers; the width parameter governs the slice
    returned by the accessor and the upper zeros on a register write. -/
private def low (v : BitVec 64) (width : Nat) := (v.truncate width).zeroExtend 64

private def sourceZeros (w : Nat) : Option (BitVec 64) := do
  let .bits n x ← StaticHelpers.sourceCall "Zeros" [.num w] | none
  guard (n == w)
  pure (BitVec.ofNat 64 x)

private def sourceExtend (v : BitVec 64) (w : Nat) : Option (BitVec 64) := do
  let .bits n x ← StaticHelpers.sourceCall "ZeroExtend" [.bits w (v.truncate w).toNat,.num 64] | none
  guard (n == 64)
  pure (BitVec.ofNat 64 x)

private theorem sourceZeros_eq (w : Nat) : sourceZeros w = some 0 := by
  rw [sourceZeros,StaticHelpers.call_eq]; simp [Local.call,guard]

private theorem sourceExtend_eq (v : BitVec 64) (w : Nat) (h : w ≤ 64) :
    sourceExtend v w = some (low v w) := by
  rw [sourceExtend,StaticHelpers.call_eq]
  have hmod := Nat.mod_lt v.toNat (Nat.two_pow_pos w)
  simp [Local.call,guard,hmod,h,low]
  apply BitVec.eq_of_toNat_eq
  simp

private def regService (n : Register) (width : Nat) (zeros extended : Option (BitVec 64)) :
    Service State (BitVec 64) where
  condition g _ := regGuard n width g
  «matches» _ _ _ := none
  atom ts s := do
    match ts with
    | "assert" :: g => if ← regGuard n width g then return .next s else none
    | ["return","_R","[","n","]","<","width","-","1",":","0",">"] =>
      return .returned s (low (s.x n) width)
    | ["return","Zeros","(","width",")"] => return .returned s (← zeros)
    | ["_R","[","n","]","=","ZeroExtend","(","value",")"] =>
      let word ← extended
      return .next { s with x := fun j => if j = n then word else s.x j }
    | ["return"] => return .returned s 0
    | _ => none

def readRegister (s : State) (n : Register) (width : Nat) : Option (BitVec 64) := do
  let p ← readXPath
  let .returned _ v ← p.run (regService n width (sourceZeros width) none) s | none
  pure v

def writeRegister (s : State) (n : Register) (width : Nat) (v : BitVec 64) : Option State := do
  let p ← writeXPath
  let .returned t _ ← p.run (regService n width none (sourceExtend v width)) s | none
  pure t

/-- Finite case split on the register *index* only. Register contents and all
    other caller state stay symbolic. -/
private theorem registerCases (P : Register → Prop)
    (h : ∀ k : Fin 32, P (BitVec.ofFin k)) (n : Register) : P n := h n.toFin

local macro "register_cases " i:ident : tactic => `(tactic|
  (apply registerCases (n := $i)
   simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
   repeat (any_goals apply And.intro)
   all_goals rfl))

theorem readRegister64_eq (s : State) (n : Register) : readRegister s n 64 = some (s.readX n) := by
  rw [readRegister,readX_parsed,sourceZeros_eq]
  register_cases n

theorem readRegister32_eq (s : State) (n : Register) :
    readRegister s n 32 = some ((s.readW n).zeroExtend 64) := by
  rw [readRegister,readX_parsed,sourceZeros_eq]
  register_cases n

theorem writeRegister64_eq (s : State) (n : Register) (v : BitVec 64) :
    writeRegister s n 64 v = some (s.writeX n v) := by
  rw [writeRegister,writeX_parsed,sourceExtend_eq _ _ (by decide)]
  register_cases n

private theorem writeRegister32_base (s : State) (n : Register) (v : BitVec 64) :
    writeRegister s n 32 v = some (s.writeX n (low v 32)) := by
  rw [writeRegister,writeX_parsed,sourceExtend_eq _ _ (by decide)]
  register_cases n

theorem writeRegister32_eq (s : State) (n : Register) (v : BitVec 32) :
    writeRegister s n 32 (v.zeroExtend 64) = some (s.writeW n v) := by
  rw [writeRegister32_base, State.writeW]
  have h : low (v.zeroExtend 64) 32 = v.zeroExtend 64 := by simp [low]
  rw [h]

def readPC (s : State) : Option Address := do
  let p ← readPCPath
  let svc : Service State Address := ⟨fun _ _ => none,fun _ _ _ => none,
    fun ts st => if ts == ["return","_PC"] then some (.returned st st.pc) else none⟩
  let .returned _ pc ← p.run svc s | none
  pure pc

theorem readPC_eq (s : State) : readPC s = some s.pc := by
  rw [readPC,readPC_parsed]; rfl

end BinaryLCM.ASL.Platform
