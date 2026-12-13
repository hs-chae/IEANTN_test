import HintDomain
import Branches

namespace HOLBridge.StatePorts
open Arm64 HOLBridge.DeepMind

/-- The complete common architecture. Index 31 is the stack pointer in this
    table. Reads of the zero register depend only on the instruction field. -/
structure Arch where
  pc : BitVec 64
  regs : BitVec 5 → BitVec 64
  vectors : BitVec 5 → BitVec 128
  flags : BitVec 4
  bytes : BitVec 64 → BitVec 8

def flagBits (p : PState) : BitVec 4 :=
  BitVec.ofBool p.n ++ BitVec.ofBool p.z ++ BitVec.ofBool p.c ++ BitVec.ofBool p.v

theorem flag_roundtrip : ∀ b : BitVec 4, flagBits (PState.ofBits4 b) = b := by decide +kernel
theorem pstate_roundtrip (p : PState) : PState.ofBits4 (flagBits p) = p := by
  rcases p with ⟨n,z,c,v⟩
  cases n <;> cases z <;> cases c <;> cases v <;> rfl

def dm (s : CpuState O V) : Arch where
  pc := s.pc
  regs i := if i = 31 then s.sp else s.regs.read i
  vectors := s.vregs.read
  flags := flagBits s.pstate
  bytes := s.mem.read8

theorem dm_reads (s : CpuState O V) (i : BitVec 5) :
    s.readReg64 (.gpr i) = (if i = 31 then 0 else (dm s).regs i) ∧
    s.readReg64 .sp = (dm s).regs 31 ∧ s.readReg64 .xzr = 0 ∧
    s.readVReg128 i = (dm s).vectors i ∧ PState.ofBits4 (dm s).flags = s.pstate := by
  by_cases h : i = 31#5 <;> simp [h, dm, CpuState.readReg64, CpuState.readVReg128, pstate_roundtrip]

/-- Independently chosen total input bytes and per-address permissions/metadata.
    All processor-private fields are inherited from the supplied seed. -/
def realize (a : Arch) (seed : CpuState O V) (attrs : BitVec 64 → Option (Perm × V)) : CpuState O V :=
  { seed with
    pc := a.pc, regs := ⟨a.regs⟩, sp := a.regs 31, vregs := ⟨a.vectors⟩,
    pstate := PState.ofBits4 a.flags, mem := ⟨fun i => some (attrs i, a.bytes i)⟩ }

theorem dm_onto (a : Arch) (seed : CpuState O V) (attrs : BitVec 64 → Option (Perm × V)) :
    dm (realize a seed attrs) = a ∧
    (∀ q, (realize a seed attrs).mem.perm q = (attrs q).map Prod.fst) ∧
    (realize a seed attrs).status = seed.status := by
  constructor
  · cases a with
    | mk pc regs vectors flags bytes =>
      simp only [dm,realize,RegFile.read,flag_roundtrip]
      congr 1
      funext i
      split <;> simp_all
  · constructor
    · intro q
      cases h : attrs q <;> simp [realize,Mem.perm,h]
    · rfl

/-- Any native event history is admissible. The other five components are the
    complete architectural coordinates furnished by the native record theorem. -/
structure NativeFields (E : Type) where
  arch : Arch
  history : E

def Related (s : NativeFields E) (t : CpuState O V) : Prop := s.arch = dm t

theorem related_coverage (a : Arch) (e : E) (seed : CpuState O V)
    (attrs : BitVec 64 → Option (Perm × V)) :
    Related ⟨a,e⟩ (realize a seed attrs) := (dm_onto a seed attrs).1.symm

theorem every_dm (s : CpuState O V) (e : E) : ∃ a : NativeFields E, Related a s := ⟨⟨dm s,e⟩,rfl⟩

def nativeAdvance (a : NativeFields E) : NativeFields E :=
  {a with arch := {a.arch with pc := a.arch.pc + 4}}

theorem advance_related (s : NativeFields E) (t : CpuState O V) (rel : Related s t) :
    Related (nativeAdvance s) t.advancePC := by
  unfold Related at *
  simp only [nativeAdvance,rel]
  rfl

#print axioms dm_onto
#print axioms advance_related
end HOLBridge.StatePorts
