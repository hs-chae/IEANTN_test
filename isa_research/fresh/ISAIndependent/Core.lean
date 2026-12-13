import Std

namespace FreshA64

abbrev Word := UInt64
abbrev RegFile := Nat → Word
abbrev ByteMem := Word → UInt8

structure Flags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving Repr, DecidableEq, BEq, Inhabited

structure State where
  pc : Word
  regs : RegFile
  sp : Word
  flags : Flags
  mem : ByteMem
  simd : Nat → BitVec 128

/-- Displacements and immediates have already undergone the encoding's extension and shift. -/
inductive Instr where
  | orr (d n m : Nat)
  | subsReg (d n m : Nat)
  | addImm (d n : Nat) (imm : Word)
  | subImm (d n : Nat) (imm : Word)
  | subsImm (d n : Nat) (imm : Word)
  | movWide (d : Nat) (value : Word)
  | umulh (d n m : Nat)
  | madd (d n m a : Nat)
  | msub (d n m a : Nat)
  | udiv (d n m : Nat)
  | bCond (cond : Nat) (offset : Word)
  | cbz (t : Nat) (offset : Word)
  | b (offset : Word)
  | strReg (t n m : Nat) (scaled : Bool)
  | ret (n : Nat)
  deriving Repr, DecidableEq, BEq, Inhabited

structure Effect where
  next : Word
  flags : Flags
  regWrite : Option (Nat × Word) := none
  spWrite : Option Word := none
  store : Option (Word × Word) := none
  deriving Repr, DecidableEq, BEq, Inhabited

def getX (r : RegFile) (n : Nat) : Word := if n == 31 then 0 else r n

def getBase (r : RegFile) (sp : Word) (n : Nat) : Word := if n == 31 then sp else r n

def readRegs : Instr → List Nat
  | .orr _ n m | .subsReg _ n m | .umulh _ n m | .udiv _ n m => [n, m]
  | .addImm _ n _ | .subImm _ n _ | .subsImm _ n _ | .ret n | .cbz n _ => [n]
  | .madd _ n m a | .msub _ n m a => [n, m, a]
  | .strReg t n m _ => [t, n, m]
  | _ => []

def usesSP : Instr → Bool
  | .addImm _ n _ | .subImm _ n _ | .subsImm _ n _ | .strReg _ n _ _ => n == 31
  | _ => false

end FreshA64
