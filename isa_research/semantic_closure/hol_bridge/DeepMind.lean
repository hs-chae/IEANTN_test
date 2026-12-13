import Logic
import Arm64.Trusted.Linux.Effects

namespace HOLBridge.DeepMind
open Arm64

def memoryTypes : String → Type
  | "A" => BitVec 64
  | _ => BitVec 8

/-- The exact same checked formula as HOL's native component assignment, on
    architecturally observable bytes. VM metadata remains a separate observation. -/
def byteGraph (a : BitVec 64) (v : BitVec 8) (m n : BitVec 64 → BitVec 8) : Prop :=
  cell.eval (Env.nil (φ := memoryTypes)) a v m n

theorem write8_graph {V : Type} [VmMeta V] (m : Mem V)
    (a : BitVec 64) (v : BitVec 8) (n : BitVec 64 → BitVec 8) :
    byteGraph a v m.read8 n ↔ (m.write8 a v).read8 = n := by
  unfold byteGraph
  apply (Logic.cell_iff memoryTypes a v m.read8 n).trans
  change (n a = v ∧ ∀ q : BitVec 64, q ≠ a → n q = m.read8 q) ↔ _
  constructor
  · rintro ⟨ha, hq⟩
    funext q
    by_cases h : q = a
    · subst q
      simpa [Mem.write8, Mem.read8] using ha.symm
    · simpa [Mem.write8, Mem.read8, h] using (hq q h).symm
  · rintro rfl
    refine ⟨?_, ?_⟩
    · simp [Mem.write8, Mem.read8]
    · intro q h
      simp [Mem.write8, Mem.read8, h]

/-- A read-only architectural byte observes every total byte assignment. The
    client supplies permissions and VM metadata independently for every cell. -/
theorem bytes_onto {V : Type} (bytes : BitVec 64 → BitVec 8)
    (attrs : BitVec 64 → Option (Perm × V)) :
    ∃ m : Mem V, m.read8 = bytes ∧ ∀ a, m.perm a = (attrs a).map Prod.fst := by
  refine ⟨⟨fun a => some (attrs a, bytes a)⟩, rfl, ?_⟩
  intro a
  cases h : attrs a with
  | none => simp [Mem.perm, h]
  | some p => cases p; simp [Mem.perm, h]

/-- The complete immediate-offset scalar action on the original DeepMind state.
    The general register index includes the SP and zero-register cases. -/
theorem load64 {O V : Type} [VmMeta V] (s : CpuState O V) (rt rn : Reg)
    (off : BitVec 64) :
    execInstPure (.ldr .W64 .X64 false rt (.Offset rn off)) s =
      (if !checkRegSPAligned s rn then s.setStatus (.Exception "SP alignment fault")
       else if !s.mem.canRead (s.readReg64 rn + off) 8 then
         s.setStatus (.Exception "permission fault")
       else (s.writeReg64 rt (s.mem.read64 (s.readReg64 rn + off))).advancePC) := rfl

theorem store64 {O V : Type} [VmMeta V] (s : CpuState O V) (rt rn : Reg)
    (off : BitVec 64) :
    execInstPure (.str .X64 rt (.Offset rn off)) s =
      (if !checkRegSPAligned s rn then s.setStatus (.Exception "SP alignment fault")
       else if !s.mem.canWrite (s.readReg64 rn + off) 8 then
         s.setStatus (.Exception "permission fault")
       else (s.setMem (s.mem.write64 (s.readReg64 rn + off) (s.readReg64 rt))).advancePC) := rfl

/-- Apply only the architectural memory observer to the whole original effect
    stream. It reports the access direction, full address and byte count. -/
inductive Access where
  | load (address : BitVec 64) (bytes : Nat)
  | store (address : BitVec 64) (bytes : Nat)
deriving DecidableEq

def observe : Effect → Option Access
  | .memRead a n => some (.load a n)
  | .memWrite a n => some (.store a n)
  | _ => none

theorem observe_effects (s t : State) (i : Instr) :
    (instEffects s t i).filterMap observe = (instEffectsBase s t i).filterMap observe := by
  unfold instEffects
  split
  · rfl
  · cases h : nonDitDataVals s t i (instEffectsBase s t i) <;> simp [h, observe]

theorem load_access (s t : State) (rt rn : Reg) (off : BitVec 64) :
    (instEffects s t (.ldr .W64 .X64 false rt (.Offset rn off))).filterMap observe =
      (if !checkRegSPAligned s rn then []
       else if s.mem.canRead (s.readReg64 rn + off) 8 then [.load (s.readReg64 rn + off) 8]
       else []) := by
  rw [observe_effects]
  cases h : checkRegSPAligned s rn <;> cases hp : s.mem.canRead (s.readReg64 rn + off) 8 <;>
    simp [instEffectsBase, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
      h, hp, observe]

theorem store_access (s t : State) (rt rn : Reg) (off : BitVec 64) :
    (instEffects s t (.str .X64 rt (.Offset rn off))).filterMap observe =
      (if !checkRegSPAligned s rn then []
       else if s.mem.canWrite (s.readReg64 rn + off) 8 then [.store (s.readReg64 rn + off) 8]
       else []) := by
  rw [observe_effects]
  cases h : checkRegSPAligned s rn <;> cases hp : s.mem.canWrite (s.readReg64 rn + off) 8 <;>
    simp [instEffectsBase, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
      h, hp, observe]

#print axioms write8_graph
#print axioms bytes_onto
#print axioms load_access
#print axioms store_access
end HOLBridge.DeepMind
