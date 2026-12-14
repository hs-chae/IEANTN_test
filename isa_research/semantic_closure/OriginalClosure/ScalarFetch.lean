import OriginalClosure.ScalarWords
import OriginalClosure.ScalarExecute
import SemanticFP.Applications

namespace OriginalClosure.Scalar
open FreshFP Float64 SemanticFP

/-- Read the four physical little-endian instruction bytes of this image. -/
def wordAt (im : Image) (i : Nat) : Option (BitVec 32) := do
  let a ← im.text[4*i]?
  let b ← im.text[4*i+1]?
  let c ← im.text[4*i+2]?
  let d ← im.text[4*i+3]?
  return BitVec.ofNat 32 (a.toNat ||| (b.toNat <<< 8) ||| (c.toNat <<< 16) ||| (d.toNat <<< 24))

def fieldsMatch (op : BinOp) (w : BitVec 32) (d n m : Nat) : Bool :=
  (w.toNat &&& (plan op).1.mask == (plan op).1.value) &&
    (r w 0).val==d && (r w 5).val==n && (r w 16).val==m

private def fast (op : BinOp) (w : BitVec 32) (d n m : Nat) : Bool :=
  (w.toNat &&& 0xffe0fc00 == tag op) && (r w 0).val==d && (r w 5).val==n && (r w 16).val==m

/-- Resolve registers only after the named XML form has accepted the actual bytes. -/
def operands (op : BinOp) (w : BitVec 32) (d n m : Nat) : Option (Fin 32 × Fin 32 × Fin 32) :=
  if fieldsMatch op w d n m then some (r w 0,r w 5,r w 16) else none

def check (raw : Option (BitVec 32)) (op : BinOp) (d n m : Nat) := raw.any (fun w => fast op w d n m)

theorem checked {raw : Option (BitVec 32)} {op : BinOp} {d n m : Nat} (h : check raw op d n m=true) :
    ∃ w, raw=some w ∧ physical op w ∧ operands op w d n m=some (r w 0,r w 5,r w 16) ∧
      (r w 0).val=d ∧ (r w 5).val=n ∧ (r w 16).val=m := by
  cases raw with
  | none => contradiction
  | some w =>
    change fast op w d n m=true at h
    have ok : fieldsMatch op w d n m=true := by simpa [fast,fieldsMatch,plan_eq] using h
    simp only [fast,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨w,rfl,(physical_iff ..).mpr h.1.1.1,by simp [operands,ok],h.1.1.2,h.1.2,h.2⟩

def fftRow (im : Image) (i : Nat) : Option FFTCore.Instr → Bool
  | some (.bin op d n m false) => check (wordAt im i) op d n m
  | _ => true

def nuRow (im : Image) (i : Nat) : Option Strict.Op → Bool
  | some (.bin op d n m) => check (wordAt im i) op d n m
  | _ => true

def bound {α : Type} (row : Nat → α → Bool) (code : Array α) :=
  (Array.range code.size).all fun i => code[i]?.any (row i)

theorem bound_at {α : Type} {row : Nat → α → Bool} {code : Array α} {i : Nat} {v : α}
    (all : bound row code=true) (atIndex : code[i]?=some v) : row i v=true := by
  obtain ⟨size,_⟩ := Array.getElem?_eq_some_iff.mp atIndex
  have actual := (Array.all_eq_true_iff_forall_mem.mp all) i (Array.mem_range.mpr size)
  simpa [atIndex] using actual

end OriginalClosure.Scalar
