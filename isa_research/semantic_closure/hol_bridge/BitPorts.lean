import Coordinates
import Init.Data.BitVec.Folds
import Init.Data.List.OfFn

namespace HOLBridge.Ports

/-- The full bit table, with every bit position observable. -/
noncomputable def bitsIso (width : Nat) : Iso (BitVec width) (Fin width → Prop) := by
  classical
  let decode (f : Fin width → Prop) : BitVec width :=
    (BitVec.ofBoolListLE (List.ofFn (fun j => decide (f j)))).cast List.length_ofFn
  have get (f : Fin width → Prop) (j : Fin width) : (decode f).getLsbD j = decide (f j) := by
    simp only [decode, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
      List.getD_eq_getElem?_getD]
    simp [j.isLt]
  refine ⟨fun w j => w.getLsbD j = true, decode, ?_, ?_⟩
  · intro w
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro j h
    simpa using get (fun k => w.getLsbD k = true) ⟨j, h⟩
  · intro f
    funext j
    exact propext (by simp only [get, decide_eq_true_eq])

abbrev Triple := Bool × Bool × Bool

def ix3 (x : Triple) : Fin 8 :=
  ⟨4 * x.1.toNat + 2 * x.2.1.toNat + x.2.2.toNat, by
    rcases x with ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> decide⟩

def un3 (i : Fin 8) : Triple :=
  (i.val.testBit 2, i.val.testBit 1, i.val.testBit 0)

theorem index3_left : ∀ x, un3 (ix3 x) = x := by
  rintro ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> decide
theorem index3_right : ∀ i, ix3 (un3 i) = i := by decide

def ix6 (x : Triple × Triple) : Fin 64 :=
  ⟨8 * (ix3 x.1).val + (ix3 x.2).val, by have := (ix3 x.1).isLt; have := (ix3 x.2).isLt; omega⟩
def un6 (i : Fin 64) : Triple × Triple :=
  (un3 ⟨i.val / 8, by omega⟩, un3 ⟨i.val % 8, by omega⟩)

theorem index6_left (x : Triple × Triple) : un6 (ix6 x) = x := by
  obtain ⟨hi,lo⟩ := x
  have hh : ((8 * (ix3 hi).val + (ix3 lo).val) / 8) = (ix3 hi).val := by
    have := (ix3 lo).isLt; omega
  have hl : ((8 * (ix3 hi).val + (ix3 lo).val) % 8) = (ix3 lo).val := by
    have := (ix3 lo).isLt; omega
  apply Prod.ext
  · exact (congrArg un3 (Fin.ext hh)).trans (index3_left hi)
  · exact (congrArg un3 (Fin.ext hl)).trans (index3_left lo)

theorem index6_right (i : Fin 64) : ix6 (un6 i) = i := by
  apply Fin.ext
  simp [ix6, un6, index3_right, Nat.div_add_mod]

abbrev BytePort := Prop → Prop → Prop → Prop
abbrev WordPort := Prop → Prop → Prop → BytePort

noncomputable def byteTables : Iso (Fin 8 → Prop) BytePort := by
  classical
  let encode (f : Fin 8 → Prop) (x y z : Prop) := f (ix3 (decide x, decide y, decide z))
  let decode (f : BytePort) (i : Fin 8) :=
    f ((un3 i).1 = true) ((un3 i).2.1 = true) ((un3 i).2.2 = true)
  refine ⟨encode, decode, ?_, ?_⟩
  · intro f
    funext i
    simp [encode, decode]
    change f (ix3 (un3 i)) ↔ f i
    rw [index3_right]
  · intro f
    funext x y z
    simp [encode, decode, index3_left]

noncomputable def wordTables : Iso (Fin 64 → Prop) WordPort := by
  classical
  let encode (f : Fin 64 → Prop) (a b c x y z : Prop) :=
    f (ix6 ((decide a, decide b, decide c), (decide x, decide y, decide z)))
  let decode (f : WordPort) (i : Fin 64) :=
    f ((un6 i).1.1 = true) ((un6 i).1.2.1 = true) ((un6 i).1.2.2 = true)
      ((un6 i).2.1 = true) ((un6 i).2.2.1 = true) ((un6 i).2.2.2 = true)
  refine ⟨encode, decode, ?_, ?_⟩
  · intro f
    funext i
    simp [encode, decode]
    change f (ix6 (un6 i)) ↔ f i
    rw [index6_right]
  · intro f
    funext a b c x y z
    simp [encode, decode, index6_left]

def compose (a : Iso α β) (b : Iso β γ) : Iso α γ where
  toFun x := b.toFun (a.toFun x)
  invFun x := a.invFun (b.invFun x)
  leftInv x := by simp only [b.leftInv, a.leftInv]
  rightInv x := by simp only [a.rightInv, b.rightInv]

noncomputable def byteIso := compose (bitsIso 8) byteTables
noncomputable def wordIso := compose (bitsIso 64) wordTables
noncomputable def memoryIso := Iso.arrow wordIso byteIso

#print axioms bitsIso
#print axioms memoryIso
end HOLBridge.Ports
