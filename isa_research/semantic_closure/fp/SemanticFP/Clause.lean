import Std.Internal.Parsec.String
import Mathlib.Data.Rat.Floor

/-! A parser for the finite grammar used by the TIEEVEN round-up assignment.
Identifiers, arithmetic comparison operators, rounding literal, shifted bit index,
boolean connectives, parentheses, lvalue and semicolon are consumed. The caller
requires end-of-input. The grammar deliberately rejects other ASL expressions. -/
namespace SemanticFP.Clause
open Std.Internal.Parsec Std.Internal.Parsec.String

inductive Expr where
  | gtHalf | eqHalf
  | bit (atIndex : ℕ) (on : Bool)
  | and (a b : Expr) | or (a b : Expr)
  deriving DecidableEq, Repr

def eval (error : ℚ) (mantissa : ℕ) : Expr → Bool
  | .gtHalf => decide (error > 1/2)
  | .eqHalf => decide (error = 1/2)
  | .bit i on => mantissa.testBit i == on
  | .and a b => eval error mantissa a && eval error mantissa b
  | .or a b => eval error mantissa a || eval error mantissa b

private def token (s : String) : Parser Unit := skipString s *> ws

private def atom : Parser Expr :=
  (do token "error"
      let gt ← (token ">" *> pure true) <|> (token "==" *> pure false)
      token "0.5"
      return if gt then .gtHalf else .eqHalf) <|>
  (do token "int_mant"; token "<"
      let i ← digits
      ws; token ">"; token "=="
      let on ← (token "'1'" *> pure true) <|> (token "'0'" *> pure false)
      return .bit i on)

private def expression : ℕ → Parser Expr
  | 0 => fail "expression depth exceeds character count"
  | n+1 => do
    let prim := atom <|> (token "(" *> expression n <* token ")")
    let conjunction := do
      let a ← prim
      (token "&&" *> (Expr.and a <$> prim)) <|> pure a
    let left ← conjunction
    (token "||" *> (Expr.or left <$> conjunction)) <|> pure left

def parse (s : String) : Option Expr :=
  (Parser.run (ws *> token "round_up" *> token "=" *> expression (s.toList.count '(' + 1) <*
    token ";" <* eof) s).toOption

def tieEven : Expr := .or .gtHalf (.and .eqHalf (.bit 0 true))

theorem tieEven_eval (x : ℚ) (m : ℕ) :
    eval x m tieEven = decide (x > 1/2 ∨ (x = 1/2 ∧ m%2=1)) := by
  have bit : m.testBit 0 = decide (m%2=1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact Nat.mod_two_eq_one_iff_testBit_zero.symm
  have general (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] :
      (decide a || (decide b && (decide c == true))) = decide (a ∨ b ∧ c) := by
    by_cases x : a <;> by_cases y : b <;> by_cases z : c <;> simp [x,y,z]
  simpa only [tieEven,eval,bit] using general (x>1/2) (x=1/2) (m%2=1)

end SemanticFP.Clause

namespace SemanticFP.Clause
open Std.Internal.Parsec Std.Internal.Parsec.String

inductive ArithmeticOp | add | sub | mul | div deriving Repr, DecidableEq

inductive Formula where
  | operand1 | operand2
  | binary (op : ArithmeticOp) (a b : Formula)
  deriving Repr, DecidableEq

def Formula.eval (x y : ℚ) : Formula → ℚ
  | .operand1 => x | .operand2 => y
  | .binary op a b =>
    match op with
    | .add => a.eval x y + b.eval x y
    | .sub => a.eval x y - b.eval x y
    | .mul => a.eval x y * b.eval x y
    | .div => a.eval x y / b.eval x y

private def infixOp : Parser ArithmeticOp :=
  (token "+" *> pure .add) <|> (token "-" *> pure .sub) <|>
  (token "*" *> pure .mul) <|> (token "/" *> pure .div)

private def input : Parser Formula :=
  (token "value1" *> pure .operand1) <|> (token "value2" *> pure .operand2)

private def arithmetic : Parser Formula := do
  let a ← input
  let op ← infixOp
  return .binary op a (← input)

inductive Assign where
  | value (expr : Formula)
  | round (expr : Formula)
  deriving Repr, DecidableEq

def parseArithmetic (s : String) : Option Assign :=
  let assignment : Parser Assign :=
    (do token "result_value"; token "="; return .value (← arithmetic)) <|>
    (do token "result"; token "="; token "FPRound"; token "("
        let e ← arithmetic
        token ","; token "fpcr"; token ")"
        return .round e)
  (Parser.run (ws *> assignment <* token ";" <* eof) s).toOption

end SemanticFP.Clause
