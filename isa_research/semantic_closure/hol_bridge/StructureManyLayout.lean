import StructureOneAction

namespace HOLBridge.Physical.StructureMany
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.FamilyMemory (ready)
open StructureOne (loadVec storeVec width)

inductive Shape where
  | q2 | d3 | q3 | d4 | q4
  deriving DecidableEq

def wide : Shape → Bool
  | .q2 | .q3 | .q4 => true
  | .d3 | .d4 => false

def count : Shape → Nat
  | .q2 => 2
  | .d3 | .q3 => 3
  | .d4 | .q4 => 4

def opcode : Shape → BitVec 4
  | .q2 => 10
  | .d3 | .q3 => 6
  | .d4 | .q4 => 2

def word (sh : Shape) (ld wb : Bool) (n m : BitVec 5) (z : BitVec 2) (d : BitVec 5) :=
  StructureOutside.word wb (wide sh) ld (opcode sh) z n (if wb then m else 0) d

def size (sh : Shape) := count sh * width (wide sh)
def increment (sh : Shape) (a : Arch) (m : BitVec 5) :=
  if m=31#5 then BitVec.ofNat 64 (size sh) else a.regs m

def loadRegs (q : Bool) (bs : BitVec 64 → BitVec 8) :
    Nat → BitVec 5 → BitVec 64 → (BitVec 5 → BitVec 128) → (BitVec 5 → BitVec 128)
  | 0,_,_,vs => vs
  | k+1,d,a,vs => loadRegs q bs k (d+1#5) (a+BitVec.ofNat 64 (width q))
      (fun j => if j=d then loadVec q a bs else vs j)

def storeRegs (q : Bool) (vs : BitVec 5 → BitVec 128) :
    Nat → BitVec 5 → BitVec 64 → (BitVec 64 → BitVec 8) → (BitVec 64 → BitVec 8)
  | 0,_,_,bs => bs
  | k+1,d,a,bs => storeRegs q vs k (d+1#5) (a+BitVec.ofNat 64 (width q)) (storeVec q a (vs d) bs)

def after (sh : Shape) (ld wb : Bool) (n m d : BitVec 5) (s : State) :=
  let a := s.arch.regs n
  let rs := if wb then fun j => if j=n then a+increment sh s.arch m else s.arch.regs j else s.arch.regs
  let vs := if ld then loadRegs (wide sh) s.arch.bytes (count sh) d a s.arch.vectors else s.arch.vectors
  let bs := if ld then s.arch.bytes else storeRegs (wide sh) s.arch.vectors (count sh) d a s.arch.bytes
  let ev : EventPorts.Payload := .inl (if ld then .inl (a,size sh) else .inr (a,size sh))
  (⟨⟨s.arch.pc+4,rs,vs,s.arch.flags,bs⟩,ev::s.history⟩ : State)

def graph (sh : Shape) (ld wb : Bool) (n m d : BitVec 5) (s t : State) :=
  s.arch.pc.toNat%4=0 ∧ (ready s.arch n → after sh ld wb n m d s=t)

private theorem width_eq (q : Bool) : width q=(SimdMemSize.ofQ q).bytes := by cases q <;> rfl

theorem loaded (q : Bool) (mem : Mem Meta) (k : Nat) (d : BitVec 5) (a : BitVec 64) (s : CpuState O Meta) :
    dm (simdLoadRegs (SimdMemSize.ofQ q) mem k d a s)=
      {dm s with vectors:=loadRegs q mem.read8 k d a (dm s).vectors} := by
  induction k generalizing d a s with
  | zero => rfl
  | succ k ih =>
    rw [simdLoadRegs,ih,loadRegs,width_eq]
    have data : mem.readSimdSized (SimdMemSize.ofQ q) a=loadVec q a mem.read8 := by cases q <;> rfl
    rw [data]
    rfl

theorem stored [VmMeta Meta] (q : Bool) (vs : BitVec 5 → BitVec 128) (k : Nat) (d : BitVec 5)
    (a : BitVec 64) (mem : Mem Meta) : (simdStoreRegs (SimdMemSize.ofQ q) vs k d a mem).read8=
      storeRegs q vs k d a mem.read8 := by
  induction k generalizing d a mem with
  | zero => rfl
  | succ k ih =>
    rw [simdStoreRegs,ih,storeRegs,width_eq]
    have data : (mem.writeSimdSized (SimdMemSize.ofQ q) a (vs d)).read8=storeVec q a (vs d) mem.read8 := by
      cases q
      · exact (WideByteMap.write64_eq ..).symm
      · exact (WideByteMap.write128_eq ..).symm
    rw [data]

#print axioms loaded
#print axioms stored
end HOLBridge.Physical.StructureMany
