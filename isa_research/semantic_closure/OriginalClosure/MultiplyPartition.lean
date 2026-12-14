import OriginalClosure.MultiplyOutside
import MultiplyFormulaTransfer

namespace OriginalClosure.MultiplyPartition
open Arm64 HOLBridge HOLBridge.StatePorts
open HOLBridge.Physical (MulFamily.sourceStep)
open FamilyMemory (bytesAt)
set_option maxHeartbeats 2000000

def shared (w : BitVec 32) : Option Multiply.Kind :=
  if w &&& 0x7fe00000#32=0x1b000000#32 then some (.acc (w.getLsbD 31) (w.getLsbD 15))
  else if w &&& 0xffe00000#32=0x9ba00000#32 then some (.long (w.getLsbD 15))
  else if w &&& 0xffe0fc00#32=0x9bc07c00#32 then some (.high false)
  else if w &&& 0xffe0fc00#32=0x9b407c00#32 then some (.high true)
  else none

theorem shared_image (w : BitVec 32) {k : Multiply.Kind} (h : shared w=some k) : w=Multiply.operands k w := by
  unfold shared at h
  split at h
  · obtain rfl := Option.some.inj h; exact (Multiply.acc_complete _).mp ‹_›
  split at h
  · obtain rfl := Option.some.inj h; exact (Multiply.long_complete _).mp ‹_›
  split at h
  · obtain rfl := Option.some.inj h; exact (Multiply.unsigned_high_complete _).mp ‹_›
  split at h
  · obtain rfl := Option.some.inj h; exact (Multiply.signed_high_complete _).mp ‹_›
  contradiction

theorem outside_iff (w : BitVec 32) (base : w &&& 0x7f000000#32=0x1b000000#32) :
    shared w=none ↔ MultiplyOutside.outside w := by
  unfold shared MultiplyOutside.outside
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

def native (w : BitVec 32) (s t : Physical.State) : Prop :=
  match shared w with
  | some k => Physical.MulFamily.sourceStep k (w.extractLsb' 5 5) (w.extractLsb' 16 5)
      (w.extractLsb' 0 5) (w.extractLsb' 10 5) s t
  | none => False

def compares [VmMeta V] (p : CpuProgram O V) (w : BitVec 32) (s : Physical.State) (y : CpuState O V) :=
  (∀ t, native w s t → ∃ u, Step p y u ∧ Related t u) ∧
  (∀ u, Step p y u → ∃ t, native w s t ∧ Related t u)

/-- The source selector covers all 2^25 words. Equivalence here concerns the
    complete common architectural state, with observations recorded separately. -/
theorem whole [VmMeta V] (p : CpuProgram O V) (w : BitVec 32) (s : Physical.State) (y : CpuState O V)
    (base : w &&& 0x7f000000#32=0x1b000000#32) (states : Related s y) (bytes : bytesAt s.arch w) :
    compares p w s y ↔ match shared w with
      | some _ => if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true else y.status≠.Running
      | none => y.status≠.Running := by
  cases hc : shared w with
  | some k =>
    have img : bytesAt s.arch (Multiply.operands k w) := (shared_image w hc) ▸ bytes
    simpa only [compares,native,hc] using Physical.MulFamily.comparison_iff k
      (w.extractLsb' 5 5) (w.extractLsb' 16 5) (w.extractLsb' 0 5) (w.extractLsb' 10 5) p s y states img
  | none =>
    have same : bytesAt (dm y) w := states ▸ bytes
    have no := MultiplyOutside.empty_iff p y w ((outside_iff w base).mp hc) same
    simpa [compares,native,hc] using no

end OriginalClosure.MultiplyPartition
