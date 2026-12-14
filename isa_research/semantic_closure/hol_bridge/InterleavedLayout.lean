import StructureManyLayout
import ShuffleLane

namespace HOLBridge.Physical.Interleaved
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open StructureOne (loadVec storeVec width)
open FamilyMemory (ready)

inductive Shape where
  | d2base | d2post | q2base | q2post | d3post | q3post
  deriving DecidableEq

def wide : Shape → Bool
  | .q2base | .q2post | .q3post => true
  | _ => false

def post : Shape → Bool
  | .d2base | .q2base => false
  | _ => true

def triple : Shape → Bool
  | .d3post | .q3post => true
  | _ => false

def count (sh : Shape) := if triple sh then 3 else 2
def opcode (sh : Shape) : BitVec 4 := if triple sh then 4 else 8
def rm (sh : Shape) (m : BitVec 5) : BitVec 5 := if triple sh then m else if post sh then 31 else 0
def size (sh : Shape) := count sh * width (wide sh)
def step (sh : Shape) := BitVec.ofNat 64 (width (wide sh))
def increment (sh : Shape) (a : Arch) (m : BitVec 5) :=
  if triple sh then (if m=31#5 then BitVec.ofNat 64 (size sh) else a.regs m) else BitVec.ofNat 64 (size sh)

inductive Element where
  | b | h | s | d
  deriving DecidableEq

def bits : Element → BitVec 2
  | .b => 0 | .h => 1 | .s => 2 | .d => 3

def fromBits (z : BitVec 2) : Element :=
  if z=0 then .b else if z=1 then .h else if z=2 then .s else .d

theorem bits_from : ∀ z : BitVec 2, bits (fromBits z)=z := by decide +kernel
theorem from_bits (z : Element) : fromBits (bits z)=z := by cases z <;> rfl

def legal (sh : Shape) (z : Element) := wide sh || decide (z≠.d)

def word (sh : Shape) (z : Element) (ld : Bool) (n m d : BitVec 5) :=
  StructureOutside.word (post sh) (wide sh) ld (opcode sh) (bits z) n (rm sh m) d

def chunk (sh : Shape) (a : BitVec 64) (bs : BitVec 64 → BitVec 8) (j : Nat) : BitVec 128 :=
  match j with
  | 0 => loadVec (wide sh) a bs
  | 1 => loadVec (wide sh) (a+step sh) bs
  | 2 => if triple sh then loadVec (wide sh) (a+BitVec.ofNat 64 (2*width (wide sh))) bs else 0
  | _ => 0

def loadData (sh : Shape) (z : Element) (s : Arch) (a : BitVec 64) (d : BitVec 5) :=
  let val := fun j => Shuffle.mix (wide sh) (bits z) (count sh) j true (chunk sh a s.bytes)
  let v := fun j => if j=d+1#5 then val 1 else if j=d then val 0 else s.vectors j
  if triple sh then fun j => if j=d+2#5 then val 2 else v j else v

def regAt (d : BitVec 5) : Nat → BitVec 5
  | 0 => d | i+1 => d+BitVec.ofNat 5 (i+1)

theorem regAt_eq (d : BitVec 5) (i : Nat) : regAt d i=d+BitVec.ofNat 5 i := by
  cases i <;> simp [regAt]

def storeData (sh : Shape) (z : Element) (s : Arch) (a : BitVec 64) (d : BitVec 5) :=
  let val := fun j => Shuffle.mix (wide sh) (bits z) (count sh) j false (fun i => s.vectors (regAt d i))
  let bs := if triple sh then storeVec (wide sh) (a+BitVec.ofNat 64 (2*width (wide sh))) (val 2) s.bytes else s.bytes
  storeVec (wide sh) a (val 0) (storeVec (wide sh) (a+step sh) (val 1) bs)

def after (sh : Shape) (z : Element) (ld : Bool) (n m d : BitVec 5) (s : State) :=
  let a := s.arch.regs n
  let rs := if post sh then fun j => if j=n then a+increment sh s.arch m else s.arch.regs j else s.arch.regs
  let vs := if ld then loadData sh z s.arch a d else s.arch.vectors
  let bs := if ld then s.arch.bytes else storeData sh z s.arch a d
  let ev : EventPorts.Payload := .inl (if ld then .inl (a,size sh) else .inr (a,size sh))
  (⟨⟨s.arch.pc+4,rs,vs,s.arch.flags,bs⟩,ev::s.history⟩ : State)

def graph (sh : Shape) (z : Element) (ld : Bool) (n m d : BitVec 5) (s t : State) :=
  if legal sh z then s.arch.pc.toNat%4=0 ∧ (ready s.arch n → after sh z ld n m d s=t) else False

end HOLBridge.Physical.Interleaved
