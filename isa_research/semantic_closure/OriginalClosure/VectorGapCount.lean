import OriginalClosure.VectorGapTrace

namespace OriginalClosure.VectorGap
open Arm64

abbrev Controls := Bool × Bool × BitVec 2 × BitVec 3
abbrev Registers := BitVec 5 × BitVec 5 × BitVec 5

def controls (w : BitVec 32) : Controls :=
  (w.getLsbD 30,w.getLsbD 29,w.extractLsb' 22 2,w.extractLsb' 11 3)

def registers (w : BitVec 32) : Registers :=
  (w.extractLsb' 16 5,w.extractLsb' 5 5,w.extractLsb' 0 5)

def assemble (c : Controls) (r : Registers) : BitVec 32 :=
  0#1 ++ BitVec.ofBool c.1 ++ BitVec.ofBool c.2.1 ++ 14#5 ++ c.2.2.1 ++ 1#1 ++
    r.1 ++ 3#2 ++ c.2.2.2 ++ 1#1 ++ r.2.1 ++ r.2.2

def named (c : Controls) : Bool :=
  (simdThreeSameFpMnemonic c.2.1 c.2.2.1 (3#2 ++ c.2.2.2)).isSome

theorem fields (c : Controls) (r : Registers) :
    domain (assemble c r) ∧ controls (assemble c r)=c ∧ registers (assemble c r)=r := by
  rcases c with ⟨q,u,sz,op⟩
  rcases r with ⟨rm,rn,rd⟩
  simp only [domain,controls,registers,assemble,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals first | (apply BitVec.eq_of_getLsbD_eq; intro i hi; interval_cases i <;> bv_normalize) | bv_normalize

theorem reconstruct {w : BitVec 32} (h : domain w) : assemble (controls w) (registers w)=w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bits := congrArg (fun x : BitVec 32 => x.getLsbD i) h
  interval_cases i <;> unfold assemble controls registers <;> bv_normalize <;>
    (try simp_all [beq_iff_eq]) <;> (try simp (disch := decide) [fieldBit] at *) <;> (try grind)

abbrev WordsWith (n : Bool) := {w : BitVec 32 // domain w ∧ named (controls w)=n}
abbrev ControlsWith (n : Bool) := {c : Controls // named c=n}

/-- Registers remain completely free in each diagnostic class. -/
def factor (n : Bool) : WordsWith n ≃ ControlsWith n × Registers where
  toFun w := (⟨controls w.val,w.property.2⟩,registers w.val)
  invFun z := ⟨assemble z.1.val z.2,(fields ..).1,by rw [(fields ..).2.1]; exact z.1.property⟩
  left_inv w := Subtype.ext (reconstruct w.property.1)
  right_inv z := Prod.ext (Subtype.ext (fields ..).2.1) (fields ..).2.2

local instance (n : Nat) : Fintype (BitVec n) := Fintype.ofEquiv (Fin (2^n)) BitVec.equivFin.toEquiv.symm

private theorem register_card : Fintype.card Registers=32768 := by
  have h : Fintype.card (BitVec 5)=32 := (Fintype.card_congr BitVec.equivFin.toEquiv).trans (Fintype.card_fin _)
  simp [Registers,Fintype.card_prod,h]

theorem classified_count (n : Bool) :
    Fintype.card (WordsWith n) = if n then 3670016 else 524288 := by
  rw [Fintype.card_congr (factor n),Fintype.card_prod,register_card]
  cases n <;> decide +kernel

end OriginalClosure.VectorGap
