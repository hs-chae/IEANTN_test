import OriginalClosure.WordTable
import OriginalClosure.ScalarApplications

namespace OriginalClosure.Scalar.Raw
open FreshFP Float64
abbrev Operands := BinOp × Nat × Nat × Nat

def which (w : BitVec 32) : Option BinOp :=
  let high := w.toNat &&& 0xffe0fc00
  if high=tag .add then some .add else if high=tag .sub then some .sub
  else if high=tag .mul then some .mul else if high=tag .div then some .div else none

theorem which_iff (w : BitVec 32) (op : BinOp) : which w=some op ↔ physical op w := by
  rw [physical_iff]
  by_cases add : w.toNat &&& 0xffe0fc00=tag .add
  · cases op <;> simp [which,add,tag]
  by_cases sub : w.toNat &&& 0xffe0fc00=tag .sub
  · cases op <;> simp [which,sub,tag]
  by_cases mul : w.toNat &&& 0xffe0fc00=tag .mul
  · cases op <;> simp [which,mul,tag]
  by_cases dv : w.toNat &&& 0xffe0fc00=tag .div
  · cases op <;> simp [which,dv,tag]
  · cases op <;> simp_all [which,tag]

def decode (raw : Option (BitVec 32)) : Option Operands := do
  let w ← raw
  let op ← which w
  return (op,(r w 0).val,(r w 5).val,(r w 16).val)

theorem decoded_fields {w : BitVec 32} {op : BinOp} {d n m : Nat} :
    decode (some w)=some (op,d,n,m) ↔ physical op w ∧ (r w 0).val=d ∧ (r w 5).val=n ∧ (r w 16).val=m := by
  cases h : which w with
  | none => simp [decode,h,←which_iff]
  | some k => simp [decode,h,←which_iff]

def fftTag : Option FFTCore.Instr → Option Operands
  | some (.bin op d n m false) => some (op,d,n,m)
  | _ => none

def nuTag : Option Strict.Op → Option Operands
  | some (.bin op d n m) => some (op,d,n,m)
  | _ => none

def audited {α} (label : Option α → Option Operands) (im : Image) (code : Array (Option α)) :=
  bound (fun i v => decide (decode (wordAt im i)=label v)) code

set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

theorem fft_table : audited fftTag FFTCore.vectorLayout.im FFTCore.sourceTable=true := by
  apply WordTable.bound (fun w v => decide (decode w=fftTag v))
  rw [FFTCore.checkedTable]
  decide +kernel

theorem scalar_table : audited fftTag FreshFP.Scalar.layout.im FreshFP.Scalar.ops=true := by
  apply WordTable.bound (fun w v => decide (decode w=fftTag v))
  rw [FreshFP.Scalar.checkedTable]
  decide +kernel

theorem harness_table : audited fftTag ScalarProcess.harnessLayout.im ScalarProcess.executableHarness.val=true := by
  apply WordTable.bound (fun w v => decide (decode w=fftTag v))
  decide +kernel

theorem nu_table : audited nuTag strictNu (Strict.table strictNu)=true := by
  apply WordTable.bound (fun w v => decide (decode w=nuTag v))
  rw [Strict.checkedDecode]
  decide +kernel

theorem at_pc {α} {label : Option α → Option Operands} {im : Image} {code : Array (Option α)}
    (ok : audited label im code=true) (size : im.text.size≤4*code.size) (no : label none=none) (i : Nat) :
    decode (wordAt im i)=label code[i]?.join := by
  cases entry : code[i]? with
  | some v => exact of_decide_eq_true (bound_at ok entry)
  | none =>
    have outside := Array.getElem?_eq_none_iff.mp entry
    cases rd : wordAt im i with
    | none => exact no.symm
    | some w => have inside := WordTable.fetched_inside rd; omega

theorem nu_size : strictNu.text.size ≤ 4*(Strict.table strictNu).size := by rw [Strict.checkedDecode]; decide +kernel

end OriginalClosure.Scalar.Raw
