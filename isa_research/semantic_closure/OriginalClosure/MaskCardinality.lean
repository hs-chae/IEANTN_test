import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.Prod

namespace OriginalClosure.MaskCardinality

abbrev Words {n : Nat} (mask pattern : BitVec n) := {w : BitVec n // w &&& mask=pattern}
local instance (n : Nat) : Fintype (BitVec n) := Fintype.ofEquiv (Fin (2^n)) BitVec.equivFin.toEquiv.symm

/-- Number of distinct raw words, taken over the actual finite bitvector type. -/
abbrev cardinality {n : Nat} (m v : BitVec n) := Fintype.card (Words m v)

abbrev Choice (mask pattern : Bool) := {b : Bool // (b && mask)=pattern}

def choices (mask pattern : Bool) : Nat :=
  if mask then 1 else if pattern then 0 else 2

theorem choice_card (mask pattern : Bool) : Fintype.card (Choice mask pattern)=choices mask pattern := by
  cases mask <;> cases pattern <;> decide +kernel

/-- Count solutions by splitting off the most significant bit. A set bit in
    the pattern outside the mask contributes zero possible assignments. -/
def count : (n : Nat) → BitVec n → BitVec n → Nat
  | 0,_,_ => 1
  | n+1,m,v => choices m.msb v.msb * count n (m.setWidth n) (v.setWidth n)

def split {n : Nat} (m v : BitVec (n+1)) :
    Words m v ≃ Choice m.msb v.msb × Words (m.setWidth n) (v.setWidth n) where
  toFun w := (⟨w.val.msb,by simpa using congrArg BitVec.msb w.property⟩,
               ⟨w.val.setWidth n,by simpa using congrArg (BitVec.setWidth n) w.property⟩)
  invFun z := ⟨BitVec.cons z.1.val z.2.val,by
    conv_lhs => rhs; rw [←BitVec.cons_msb_setWidth m]
    rw [BitVec.cons_and_cons,z.1.property,z.2.property,BitVec.cons_msb_setWidth]⟩
  left_inv w := Subtype.ext (BitVec.cons_msb_setWidth w.val)
  right_inv z := by ext <;> simp

theorem card (n : Nat) (m v : BitVec n) : Fintype.card (Words m v)=count n m v := by
  induction n with
  | zero =>
    have hm : m=0 := Subsingleton.elim ..; have hv : v=0 := Subsingleton.elim ..
    subst m; subst v; decide +kernel
  | succ n ih =>
    rw [Fintype.card_congr (split m v),Fintype.card_prod,choice_card,ih]
    rfl

end OriginalClosure.MaskCardinality
