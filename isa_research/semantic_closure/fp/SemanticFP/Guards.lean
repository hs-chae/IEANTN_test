import SemanticFP.Clause

namespace SemanticFP.Guard
open Std.Internal.Parsec Std.Internal.Parsec.String

inductive Variable | inf1 | inf2 | zero1 | zero2 | sign1 | sign2 deriving Repr, DecidableEq
inductive Expr
  | var (v : Variable) | const (v : Bool) | neg (x : Expr) | eq (x y : Expr)
  | and (x y : Expr) | or (x y : Expr)
  deriving Repr, DecidableEq

def eval (env : Variable → Bool) : Expr → Bool
  | .var v => env v | .const v => v | .neg x => !(eval env x)
  | .eq x y => eval env x == eval env y
  | .and x y => eval env x && eval env y | .or x y => eval env x || eval env y

private def token (s : String) : Parser Unit := skipString s *> ws

private def leaf : Parser Expr :=
  (token "inf1" *> pure (.var .inf1)) <|> (token "inf2" *> pure (.var .inf2)) <|>
  (token "zero1" *> pure (.var .zero1)) <|> (token "zero2" *> pure (.var .zero2)) <|>
  (token "sign1" *> pure (.var .sign1)) <|> (token "sign2" *> pure (.var .sign2)) <|>
  (token "'0'" *> pure (.const false)) <|> (token "'1'" *> pure (.const true))

private def chain (symbol : String) (join : Expr → Expr → Expr)
    (atom : Parser Expr) : ℕ → Expr → Parser Expr
  | 0, a => pure a
  | n+1, a => (do token symbol; let b ← atom; chain symbol join atom n (join a b)) <|> pure a

private def predicate (width : ℕ) : ℕ → Parser Expr
  | 0 => fail "nested expressions exceed original opening parentheses"
  | depth+1 => do
    let simple := leaf <|> (token "(" *> predicate width depth <* token ")")
    let atom := (token "NOT" *> token "(" *> (Expr.neg <$> predicate width depth) <* token ")") <|> simple
    let eq := do
      let a ← atom
      (token "==" *> (Expr.eq a <$> atom)) <|> pure a
    let conjunction := do let a ← eq; chain "&&" Expr.and eq width a
    let a ← conjunction
    chain "||" Expr.or conjunction width a

/-- The enclosing statement keyword and consequent marker are part of the checked text. -/
def parse (s : String) : Option Expr :=
  (Parser.run (ws *> (token "if" <|> token "elsif") *>
    predicate (s.toList.count '&'+s.toList.count '|'+1) (s.toList.count '('+1) <*
    token "then" <* eof) s).toOption

end SemanticFP.Guard
