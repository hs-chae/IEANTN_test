namespace HOLBridge

inductive Ty where
  | prop
  | atom (name : String)
  | arr (dom cod : Ty)
deriving DecidableEq

def Ty.denote (φ : String → Type) : Ty → Type
  | .prop => Prop
  | .atom n => φ n
  | .arr a b => a.denote φ → b.denote φ

inductive Var : List Ty → Ty → Type where
  | head : Var (t :: Γ) t
  | tail : Var Γ t → Var (u :: Γ) t

inductive Term : List Ty → Ty → Type where
  | var : Var Γ t → Term Γ t
  | eq (t : Ty) : Term Γ (.arr t (.arr t .prop))
  | app : Term Γ (.arr a b) → Term Γ a → Term Γ b
  | lam (a : Ty) : Term (a :: Γ) b → Term Γ (.arr a b)

def Env (φ : String → Type) (Γ : List Ty) := ∀ {t}, Var Γ t → t.denote φ

def Env.cons {φ : String → Type} (x : a.denote φ) (e : Env φ Γ) : Env φ (a :: Γ)
  | _, .head => x
  | _, .tail v => e v

def Env.nil {φ : String → Type} : Env φ [] := fun {_} v => nomatch v

def Term.eval {φ : String → Type} : Term Γ t → Env φ Γ → t.denote φ
  | .var v, e => e v
  | .eq _, _ => Eq
  | .app f x, e => f.eval e (x.eval e)
  | .lam _ b, e => fun x => b.eval (e.cons x)

def Ty.tokens : Ty → List String
  | .prop => ["B"]
  | .atom n => ["X", n]
  | .arr a b => "F" :: (a.tokens ++ b.tokens)

def Var.idx : Var Γ t → Nat
  | .head => 0
  | .tail v => v.idx + 1

def Term.tokens : Term Γ t → List String
  | .var v => ["V", toString v.idx]
  | .eq a => "E" :: a.tokens
  | .lam a b => "L" :: (a.tokens ++ b.tokens)
  | .app f x => "A" :: (f.tokens ++ x.tokens)

def encode {t : Ty} (label : String) (term : Term [] t) : String :=
  String.intercalate " " (label :: term.tokens) ++ "\n"

end HOLBridge
