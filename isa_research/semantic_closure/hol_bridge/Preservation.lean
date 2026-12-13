import Calculus

namespace HOLBridge

/-- Bijection between two interpretations of a HOL carrier. -/
structure Iso (α β : Type) where
  toFun : α → β
  invFun : β → α
  leftInv : ∀ x, invFun (toFun x) = x
  rightInv : ∀ x, toFun (invFun x) = x

def Iso.refl (α : Type) : Iso α α := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def Iso.arrow (a : Iso α β) (b : Iso γ δ) : Iso (α → γ) (β → δ) where
  toFun f x := b.toFun (f (a.invFun x))
  invFun g x := b.invFun (g (a.toFun x))
  leftInv f := funext fun x => by simp only [a.leftInv, b.leftInv]
  rightInv g := funext fun x => by simp only [a.rightInv, b.rightInv]

def Ty.transport {φ ψ : String → Type} (e : ∀ n, Iso (φ n) (ψ n)) :
    ∀ t : Ty, Iso (t.denote φ) (t.denote ψ)
  | .atom n => e n
  | .prop => Iso.refl Prop
  | .arr a b => Iso.arrow (a.transport e) (b.transport e)

def Env.transport {φ ψ : String → Type} (e : ∀ n, Iso (φ n) (ψ n)) (ρ : Env φ Γ) :
    Env ψ Γ := fun {t} v => (t.transport e).toFun (ρ v)

/-- Relabeling any carriers and transporting free variables commutes with
    *every* term in the supported equality and simply typed lambda fragment. -/
theorem Term.eval_transport {φ ψ : String → Type} (e : ∀ n, Iso (φ n) (ψ n))
    {Γ t} (term : Term Γ t) (ρ : Env φ Γ) :
    (t.transport e).toFun (term.eval ρ) = term.eval (ρ.transport e) := by
  induction term with
  | var => rfl
  | eq a =>
    funext x y
    apply propext
    change (a.transport e).invFun x = (a.transport e).invFun y ↔ x = y
    constructor
    · intro h
      simpa only [(a.transport e).rightInv] using congrArg (a.transport e).toFun h
    · exact congrArg _
  | @app Γ a b f x ihf ihx =>
    change _ = f.eval (ρ.transport e) (x.eval (ρ.transport e))
    rw [← ihf, ← ihx]
    change _ = (b.transport e).toFun (f.eval ρ ((a.transport e).invFun _))
    rw [(a.transport e).leftInv]
    rfl
  | @lam Γ b a body ih =>
    funext x
    change (b.transport e).toFun (body.eval (ρ.cons ((a.transport e).invFun x))) = _
    rw [ih]
    apply congrArg (fun u : Env ψ (_ :: _) => body.eval u)
    funext ty v
    cases v with
    | head => exact (a.transport e).rightInv x
    | tail => rfl

#print axioms Term.eval_transport
end HOLBridge
