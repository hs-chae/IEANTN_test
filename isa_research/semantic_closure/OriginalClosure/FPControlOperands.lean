import OriginalClosure.FPControlWords

namespace OriginalClosure.FPControl

inductive Decoded where
  | cmp (left : Nat) (right : Option Nat) (signal : Bool)
  | select (dst left right : Nat) (condition : BitVec 4)
  deriving DecidableEq, Repr

private def register (f : Form) (w : BitVec 32) : String → Option Nat
  | "n" => bits f "Rn" w
  | "m" => bits f "Rm" w
  | _ => none

def decode (f : Form) (w : BitVec 32) : Option Decoded := do
  guard (accepts f w)
  let body := op f
  guard (body.size=64)
  let left ← register f w body.trueReg
  let right ← register f w body.falseReg
  if f=.select then
    let d ← bits f "Rd" w
    let c ← bits f "cond" w
    return .select d left right (BitVec.ofNat 4 c)
  let opc ← bits f "opc" w
  let signal ← body.signalBit
  let zeroIndex ← body.zeroBit
  return .cmp left (if opc.testBit zeroIndex then none else some right) (opc.testBit signal)

theorem reg_decode (n m : BitVec 5) :
    decode .compareRegs (regWord n m)=some (.cmp n.toNat (some m.toNat) true) := by
  obtain ⟨a,b,c⟩ := reg_operands n m
  have live := (reg_image _).mpr ⟨n,m,rfl⟩
  simp [decode,live,op_eq,register,a,b,c]
  decide

theorem zero_decode (n : BitVec 5) :
    decode .compareZero (zeroWord n)=some (.cmp n.toNat none true) := by
  obtain ⟨a,b,c⟩ := zero_operands n
  have live := (zero_image _).mpr ⟨n,rfl⟩
  simp [decode,live,op_eq,register,a,b,c]
  decide

theorem select_decode (d n m : BitVec 5) (c : BitVec 4) :
    decode .select (selWord d n m c)=some (.select d.toNat n.toNat m.toNat c) := by
  obtain ⟨a,b,e,h⟩ := select_operands d n m c
  have live := (select_image _).mpr ⟨d,n,m,c,rfl⟩
  simp [decode,live,op_eq,register,a,b,e,h]

end OriginalClosure.FPControl
