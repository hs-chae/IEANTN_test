import OriginalClosure.VectorElem
import OriginalClosure.VectorWords
import OriginalClosure.ScalarExecute

namespace OriginalClosure.Vector
open SemanticFP

def sourceVector (left right : BitVec 128) : String → Option (BitVec 128)
  | "operand1" => some left | "operand2" => some right | _ => none

def laneStep (rule : Body) (left right : BitVec 128) (acc : BitVec 128 × Nat) (i : Nat) :
    Option (BitVec 128 × Nat) := do
  let a ← readLane (← sourceVector left right rule.leftVec) i
  let b ← readLane (← sourceVector left right rule.rightVec) i
  let (v,inexact) ← Arm.sourceBinary rule.op a b
  let result ← writeLane acc.1 i v
  return (result,RegisterSource.inexactFPSR acc.2 inexact)

def loop (f : Form) (count : Nat) (left right initial : BitVec 128) (status : Nat) := do
  let rule ← body f
  let indices := List.range' rule.start (count-rule.below+1-rule.start)
  indices.foldlM (laneStep rule left right) (initial,status)

theorem repack (v : BitVec 128) :
    packed ⟨v.extractLsb' 0 64⟩ ⟨v.extractLsb' 64 64⟩=v := by
  change _ ++ _ = v
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 64=0+64)]
  exact BitVec.extractLsb'_eq_self

/-- Both lane writes execute in source order. The arbitrary contents of the uninitialized
    result disappear; each lane processes the FPSR returned by the preceding lane. -/
theorem loop_two (f : Form) (al ah bl bh : UInt64) (seed : BitVec 128) (status : Nat) :
    loop f 2 (packed al ah) (packed bl bh) seed status =
      (do let (l,ix) ← Arm.sourceBinary (operator f) al bl
          let (h,iy) ← Arm.sourceBinary (operator f) ah bh
          return (packed l h,RegisterSource.inexactFPSR (RegisterSource.inexactFPSR status ix) iy)) := by
  rw [←repack seed]
  let oldL : UInt64 := ⟨seed.extractLsb' 0 64⟩
  let oldH : UInt64 := ⟨seed.extractLsb' 64 64⟩
  have idx : List.range' 0 (2-1+1-0)=[0,1] := by decide
  cases a : Arm.sourceBinary (operator f) al bl with
  | none => simp [loop,body_parsed,idx,laneStep,sourceVector,(reads al ah).1,(reads bl bh).1,a]
  | some p =>
    obtain ⟨l,ix⟩ := p
    have first := (writes oldL oldH l).1
    change writeLane (packed _ _) 0 l=some (packed l _) at first
    cases b : Arm.sourceBinary (operator f) ah bh with
    | none => simp [loop,body_parsed,idx,laneStep,sourceVector,(reads al ah).1,(reads bl bh).1,
                    (reads al ah).2,(reads bl bh).2,a,b,first,oldL,oldH] at *
    | some p =>
      obtain ⟨h,iy⟩ := p
      have second := (writes l oldH h).2
      simp [loop,body_parsed,idx,laneStep,sourceVector,(reads al ah).1,(reads bl bh).1,
            (reads al ah).2,(reads bl bh).2,a,b,first,second,oldL,oldH] at *

def writeZ {words : Nat} (before : Fin words → UInt64) (result : BitVec 128)
    (sve clear : Bool) (vl : Nat) (j : Fin words) : UInt64 :=
  let active := if sve then vl else Scalar.vport.fallbackBits/64
  let scope := if clear then Scalar.vport.onTrue else Scalar.vport.onFalse
  if scope==.whole || j.val<active then
    if j.val=0 then ⟨result.extractLsb' 0 64⟩ else if j.val=1 then ⟨result.extractLsb' 64 64⟩ else 0
  else before j

theorem vector_write {words} (before : Fin words → UInt64) (lo hi : UInt64) (sve clear : Bool)
    (vl : Nat) (j : Fin words) :
    writeZ before (packed lo hi) sve clear vl j =
      (if clear || j.val<(if sve then vl else 2) then
        (if j.val=0 then lo else if j.val=1 then hi else 0) else before j) := by
  have low : (packed lo hi).extractLsb' 0 64=lo.toBitVec :=
    BitVec.extractLsb'_append_eq_right (a:=hi.toBitVec) (b:=lo.toBitVec)
  have high : (packed lo hi).extractLsb' 64 64=hi.toBitVec :=
    BitVec.extractLsb'_append_eq_left (a:=hi.toBitVec) (b:=lo.toBitVec)
  cases clear <;> simp [writeZ,Scalar.vport_eq,low,high]

inductive Effect (words : Nat) where
  | access (target : Fin 4)
  | outside
  | write (d : Nat) (dst : Fin words → UInt64) (fpsr : Nat)

def execute {words} (spec : Scalar.Setup) (f : Form) (w : BitVec 32) (z : Nat → Fin words → UInt64)
    (width : 2≤words) (initial : BitVec 128) (fpsr : Nat) : Option (Effect words) := do
  let (d,n,m,count) ← resolve f w
  if let some target := Scalar.trapTarget spec.controls then return .access target
  if spec.fpcr≠0 then return .outside
  let read := fun i => packed (z i ⟨0,by omega⟩) (z i ⟨1,by omega⟩)
  match loop f count (read n) (read m) initial fpsr with
  | none => return .outside
  | some (dst,s) => return .write d (writeZ (z d) dst spec.sve spec.zeroUpper spec.vl) s

end OriginalClosure.Vector
