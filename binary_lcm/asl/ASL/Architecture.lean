import Std

/-! Functional observations of one AArch64 processing element in the routine's
    flat, little-endian normal-memory environment. The interpreter accesses these
    values through register, fetch, store, and branch operations. -/
namespace BinaryLCM.Reference

abbrev Address := BitVec 64
abbrev Register := BitVec 5

@[ext] structure Protection where
  read : Bool
  write : Bool
  execute : Bool
  deriving DecidableEq, Repr

@[ext] structure Memory where
  byte : Address → BitVec 8
  protection : Address → Option Protection

namespace Memory

inductive Access | read | write | fetch deriving DecidableEq

/-- W^X is part of the loader/platform contract. Code fetches need execute
    permission. Normal reads and writes observe one stable mapping. -/
def permits : Access → Option Protection → Bool
  | _, none => false
  | .read, some p => p.read
  | .write, some p => p.write && !p.execute
  | .fetch, some p => p.execute

def accessible (m : Memory) (mode : Access) (a : Address) : Nat → Bool
  | 0 => true
  | n+1 => permits mode (m.protection a) && accessible m mode (a+1) n

/-- Little-endian concatenation, with the lowest address at bits 7:0. -/
def loadLE (m : Memory) (a : Address) : (n : Nat) → BitVec (8*n)
  | 0 => 0#0
  | n+1 => loadLE m (a+1) n ++ m.byte a

abbrev fetch32 (m : Memory) (a : Address) : BitVec 32 := loadLE m a 4
abbrev read64 (m : Memory) (a : Address) : BitVec 64 := loadLE m a 8

/-- A normal store changes data, retaining the address-space mapping. -/
def writeByte (m : Memory) (a : Address) (v : BitVec 8) : Memory :=
  { m with byte := fun p => if p = a then v else m.byte p }

def storeLE (m : Memory) (a : Address) (v : BitVec 64) : Nat → Memory
  | 0 => m
  | n+1 => (storeLE m a v n).writeByte (a + BitVec.ofNat 64 n) (v.extractLsb' (8*n) 8)

abbrev write64 (m : Memory) (a : Address) (v : BitVec 64) := storeLE m a v 8

end Memory

@[ext] structure Flags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving DecidableEq, Repr

@[ext] structure State where
  pc : Address
  x : Register → BitVec 64
  sp : BitVec 64
  flags : Flags
  mem : Memory
  vregs : Register → BitVec 128
  fpsr : BitVec 32
  tpidrEl0 : BitVec 64
  dit : Bool

namespace State

/-- Shared X accessor: register number 31 reads as zeros. The physical
    register-file function's unused index 31 is invisible through this accessor. -/
def readX (s : State) (i : Register) := if i = 31 then 0#64 else s.x i

def readW (s : State) (i : Register) : BitVec 32 := (s.readX i).truncate 32

def writeX (s : State) (i : Register) (v : BitVec 64) : State :=
  if i = 31 then s else { s with x := fun j => if j = i then v else s.x j }

def writeW (s : State) (i : Register) (v : BitVec 32) : State :=
  s.writeX i (v.zeroExtend 64)

def readBase (s : State) (i : Register) := if i = 31 then s.sp else s.x i

def writeBase (s : State) (i : Register) (v : BitVec 64) : State :=
  if i = 31 then { s with sp := v } else s.writeX i v

def setPC (s : State) (pc : Address) : State := { s with pc }
def advance (s : State) := s.setPC (s.pc+4)
def writeFlags (s : State) (f : Flags) : State := { s with flags := f }
def store64 (s : State) (a : Address) (v : BitVec 64) : State :=
  { s with mem := s.mem.write64 a v }

/-- One aligned instruction fetch. An inaccessible/misaligned fetch faults. -/
def fetch (s : State) : Option (BitVec 32) :=
  if s.pc.extractLsb' 0 2 = 0 ∧ s.mem.accessible .fetch s.pc 4 = true
  then some (s.mem.fetch32 s.pc) else none

end State
end BinaryLCM.Reference
