import EarlyReturn.Behavior
import ASL.PlatformHelperSyntax
import FreshFP.FFTW
import FreshFP.Nu

namespace EarlyReturn.Applications.Folded
open BinaryLCM.ASL.Offside BinaryLCM.ASL.Platform FreshFP

inductive Rhs | lowWord | zeros deriving DecidableEq

def rhs : List String → Option Rhs
  | ["return","_R","[","n","]","<","width","-","1",":","0",">"] => some .lowWord
  | ["return","Zeros","(","width",")"] => some .zeros
  | _ => none

structure Program where
  maximum : Nat
  zeroIndex : Nat
  yes : Rhs
  no : Rhs
  deriving DecidableEq

def source : Option Program := do
  let .seq (.atom ["assert","n",">","=","0","&","&","n","<","=",hi])
    (.seq (.atom ["assert","width","IN","{","8",",","16",",","32",",","64","}"])
      (.branch ["n","!","=",k] (.atom yes) (.atom no))) ← readXPath | none
  return ⟨← BinaryLCM.ASL.Lexer.decimal hi,← BinaryLCM.ASL.Lexer.decimal k,← rhs yes,← rhs no⟩

theorem source_eq : source = some ⟨31,31,.lowWord,.zeros⟩ := by rw [source,readX_parsed]; rfl

/-- The optional patch lookup/caller read happens before raising the return. -/
private def send (v : UInt64) : Action UInt64 :=
  match interpreted (fun (w : UInt64) (_ : Unit) => (Result.ok () (Value.scalar w) : Result Unit Unit (Value UInt64))) () (.single v) with
  | some (.ok _ [.scalar w]) => .done w
  | _ => .fault

private theorem sends (v : UInt64) : send v = .done v := by simp only [send,interpreted,bindings.1,Option.bind_some]; rfl

def expression (s : Patch) (n : Nat) : Rhs → Action UInt64
  | .lowWord => (optional (.reg n) ((lookup n s.regs).map UInt64.toNat)).chain (fun bits => send bits.toUInt64)
  | .zeros => send 0

def read (s : Patch) (n : Nat) : Action UInt64 :=
  match source with
  | some p => if n ≤ p.maximum then expression s n (if n != p.zeroIndex then p.yes else p.no) else .fault
  | none => .fault

theorem permitted (s : Patch) (n : Nat) (h : n ≤ 31) : read s n = FreshFP.xread s n := by
  rw [read,source_eq]
  by_cases z : n = 31
  · subst n; simp [expression,sends,xread]; rfl
  · simp [expression,sends,xread,h,z]; rfl

theorem rejected (s : Patch) (n : Nat) (h : 31 < n) : read s n = .fault := by simp [read,source_eq,show ¬ n ≤ 31 from Nat.not_le_of_lt h]

/-- Preserve the older total Nat-index interface outside the original register
 bounds, and use the parsed helper on every 5-bit architectural register. -/
def port (s : Patch) (n : Nat) : Action UInt64 := if n ≤ 31 then read s n else FreshFP.xread s n

theorem port_eq : port = FreshFP.xread := by
  funext s n; by_cases h : n ≤ 31 <;> simp [port,h,permitted]

end EarlyReturn.Applications.Folded
