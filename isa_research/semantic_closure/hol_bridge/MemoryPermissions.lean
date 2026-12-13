import FetchedMemory
namespace HOLBridge.SiteMemory
open Arm64 HOLBridge.StatePorts

/-- Bytewise meaning of a possibly wrapping permission interval. -/
theorem allPerm_iff (m : Mem V) (f : Option Perm → Bool) (a : BitVec 64) (n : Nat) :
    m.allPerm f a n = true ↔ ∀ i, i<n → f (m.perm (a+BitVec.ofNat 64 i)) = true := by
  induction n generalizing a with
  | zero => simp [Mem.allPerm]
  | succ n ih =>
    rw [Mem.allPerm,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,rest⟩ i hi
      cases i with
      | zero => simpa using h
      | succ k =>
        have eq : a+BitVec.ofNat 64 (k+1) = a+1#64+BitVec.ofNat 64 k := by
          rw [Nat.add_comm k,BitVec.ofNat_add,BitVec.add_assoc]
        rw [eq]
        exact rest k (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega),?_⟩
      intro k hk
      have eq : a+BitVec.ofNat 64 (k+1) = a+1#64+BitVec.ofNat 64 k := by
        rw [Nat.add_comm k,BitVec.ofNat_add,BitVec.add_assoc]
      exact eq ▸ h (k+1) (by omega)

def separateFor (length : Nat) (pc a : BitVec 64) : Prop :=
  ∀ i, i<4 → ∀ j, j<length → pc+BitVec.ofNat 64 i ≠ a+BitVec.ofNat 64 j

theorem writable_disjoint_for (length : Nat) (m : Mem V) (pc a : BitVec 64)
    (fetch : m.canExec pc 4=true) (data : m.canWrite a length=true) : separateFor length pc a := by
  intro i hi j hj eq
  have x := (allPerm_iff m Option.x pc 4).mp fetch i hi
  have wx := (allPerm_iff m (fun p => p.w && !p.x) a length).mp data j hj
  rw [eq] at x
  simp [x] at wx

/-- Arbitrary shared byte assignments admit executable fetch and successful
    store precisely when their respective byte sets are disjoint. -/
theorem store_permission_coverage_for (length : Nat) (a : Arch) (seed : CpuState O Unit) (address : BitVec 64) :
    (∃ d : CpuState O Unit, dm d = a ∧ d.status=seed.status ∧ d.mem.canExec a.pc 4=true ∧ d.mem.canWrite address length=true)
      ↔ separateFor length a.pc address := by
  constructor
  · rintro ⟨d,_,_,x,w⟩
    exact writable_disjoint_for length d.mem a.pc address x w
  · intro disjoint
    classical
    let here (q : BitVec 64) := ∃ i, i<4 ∧ q=a.pc+BitVec.ofNat 64 i
    let attrs (q : BitVec 64) : Option (Perm × Unit) := some ((if here q then Perm.rx else Perm.rw),())
    let d := realize a seed attrs
    have info := dm_onto a seed attrs
    refine ⟨d,info.1,rfl,(allPerm_iff d.mem Option.x a.pc 4).mpr ?_,
      (allPerm_iff d.mem (fun p => p.w && !p.x) address length).mpr ?_⟩
    · intro i hi
      have take : here (a.pc+BitVec.ofNat 64 i) := ⟨i,hi,rfl⟩
      change ((realize a seed attrs).mem.perm _).x=true
      rw [info.2.1]
      simp [attrs,take,Perm.rx]
    · intro j hj
      have skip : ¬here (address+BitVec.ofNat 64 j) := by
        rintro ⟨i,hi,h⟩
        exact disjoint i hi j hj h.symm
      change (((realize a seed attrs).mem.perm _).w && !((realize a seed attrs).mem.perm _).x)=true
      rw [info.2.1]
      simp [attrs,skip,Perm.rw]

theorem load_permission_coverage_for (length : Nat) (a : Arch) (seed : CpuState O Unit) (address : BitVec 64) :
    ∃ d : CpuState O Unit, dm d = a ∧ d.status=seed.status ∧ d.mem.canExec a.pc 4=true ∧ d.mem.canRead address length=true := by
  let attrs (_ : BitVec 64) : Option (Perm × Unit) := some (Perm.rx,())
  refine ⟨realize a seed attrs,(dm_onto a seed attrs).1,rfl,?_,?_⟩
  · exact (allPerm_iff _ _ _ _).mpr (fun _ _ => rfl)
  · rw [Mem.canRead,Bool.and_eq_true]
    refine ⟨(allPerm_iff _ _ _ _).mpr (fun _ _ => rfl),?_⟩
    induction length generalizing address with
    | zero => rfl
    | succ len ih => exact ih (address+1#64)

abbrev separate := separateFor 8
theorem writable_disjoint (m : Mem V) (pc a : BitVec 64)
    (fetch : m.canExec pc 4=true) (data : m.canWrite a 8=true) : separate pc a :=
  writable_disjoint_for 8 m pc a fetch data

theorem store_permission_coverage (a : Arch) (seed : CpuState O Unit) (address : BitVec 64) :
    (∃ d : CpuState O Unit, dm d=a ∧ d.status=seed.status ∧ d.mem.canExec a.pc 4=true ∧
      d.mem.canWrite address 8=true) ↔ separate a.pc address :=
  store_permission_coverage_for 8 a seed address

theorem load_permission_coverage (a : Arch) (seed : CpuState O Unit) (address : BitVec 64) :
    ∃ d : CpuState O Unit, dm d=a ∧ d.status=seed.status ∧ d.mem.canExec a.pc 4=true ∧
      d.mem.canRead address 8=true := load_permission_coverage_for 8 a seed address

#print axioms store_permission_coverage
#print axioms load_permission_coverage
end HOLBridge.SiteMemory
