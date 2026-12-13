import LCMClosure.Store
import ISAIndependent.Checked

namespace LCMClosure
open Arm64

/-- Architectural observations of the independent integer machine. Register 31 is
    interpreted by the instruction as SP or ZR. Unused natural indices have no ISA name. -/
structure ArchitecturalEq (x y : FreshA64.State) : Prop where
  pc : x.pc = y.pc
  sp : x.sp = y.sp
  nzcv : x.flags = y.flags
  xregs : ∀ n : Fin 31, x.regs n = y.regs n
  qregs : ∀ n : Fin 32, x.simd n = y.simd n
  bytes : x.mem = y.mem

theorem ArchitecturalEq.refl (s : FreshA64.State) : ArchitecturalEq s s :=
  ⟨rfl,rfl,rfl,fun _ => rfl,fun _ => rfl,rfl⟩

def translatedMap {V : Type} [VmMeta V] (m : Mem V) (alignment : Bool) : FreshA64.FlatMap where
  executable a := (m.perm a.toBitVec).x
  writable a := (m.perm a.toBitVec).w && !(m.perm a.toBitVec).x
  readable a := (m.perm a.toBitVec).r && m.metaReadable a.toBitVec
  alignData := alignment

def Coherent (p : FreshA64.FlatMap) : Prop :=
  ∀ a, p.writable a = true → p.executable a = false

theorem map_coherent {V : Type} [VmMeta V] (m : Mem V) (align : Bool) :
    Coherent (translatedMap m align) := by
  intro a
  simp [translatedMap]

def realizeArchitecture (s : FreshA64.State) (p : FreshA64.FlatMap) (side : CpuState Unit Unit) :
    CpuState Unit Unit :=
  {side with
    pc := s.pc.toBitVec
    sp := s.sp.toBitVec
    regs := ⟨fun n => (s.regs n.toNat).toBitVec⟩
    vregs := ⟨fun n => s.simd n.toNat⟩
    pstate := ⟨s.flags.n,s.flags.z,s.flags.c,s.flags.v⟩
    mem := Mem.ofFn (fun a => (s.mem (.ofBitVec a)).toBitVec)
      (fun a => some ⟨p.readable (.ofBitVec a),p.writable (.ofBitVec a),p.executable (.ofBitVec a)⟩) }

theorem realize_architecture (s : FreshA64.State) (p : FreshA64.FlatMap) (side : CpuState Unit Unit) :
    ArchitecturalEq (FreshTransfer.project (realizeArchitecture s p side)) s ∧
    FreshTransfer.extra (realizeArchitecture s p side) = FreshTransfer.extra side := by
  refine ⟨⟨rfl,rfl,?_,?_,?_,rfl⟩,rfl⟩
  · rfl
  · intro n
    have h : n.val < 32 := by omega
    simp [realizeArchitecture,FreshTransfer.project,FreshTransfer.regs,RegFile.read,h,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  · intro n
    simp [realizeArchitecture,FreshTransfer.project,VRegFile.read,BitVec.toNat_ofNat,Nat.mod_eq_of_lt n.isLt]

theorem realizes_map_iff (s : FreshA64.State) (p : FreshA64.FlatMap) (side : CpuState Unit Unit) :
    translatedMap (realizeArchitecture s p side).mem p.alignData = p ↔ Coherent p := by
  constructor
  · intro eq
    exact eq ▸ map_coherent (realizeArchitecture s p side).mem p.alignData
  · intro h
    cases p with
    | mk x r w align =>
      apply (FreshA64.FlatMap.mk.injEq ..).mpr
      refine ⟨rfl,?_,?_,rfl⟩
      · funext a
        change (r a && true) = r a
        simp
      · funext a
        change (w a && !x a) = w a
        cases hw : w a with
        | false => rfl
        | true => simp [show x a = false from h a hw]

/-- Coverage in both directions on architectural data. Even for a fixed choice of
    the extra native fields, any architectural entry with a coherent map is representable. -/
theorem fresh_coverage (s : FreshA64.State) (p : FreshA64.FlatMap) (side : CpuState Unit Unit) :
    (∃ d : CpuState Unit Unit, ArchitecturalEq (FreshTransfer.project d) s ∧
      translatedMap d.mem p.alignData = p ∧ FreshTransfer.extra d = FreshTransfer.extra side) ↔
      Coherent p := by
  constructor
  · rintro ⟨d,_,eq,_⟩
    exact eq ▸ map_coherent d.mem p.alignData
  · intro h
    obtain ⟨obs,frame⟩ := realize_architecture s p side
    exact ⟨_,obs,(realizes_map_iff s p side).2 h,frame⟩
end LCMClosure
