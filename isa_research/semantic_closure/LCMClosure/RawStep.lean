import LCMClosure.Permissions
import Transfer.Fetch

namespace LCMClosure.Store
open Arm64
variable {O V : Type} [VmMeta V]

private theorem nz (u : BitVec 5) : u.toNat = 31 ↔ u = 31#5 := by
  constructor <;> intro h
  · exact BitVec.eq_of_toNat_eq h
  · simp [h]

private theorem read_zr {x y : FreshA64.State} (obs : ArchitecturalEq x y) (r : BitVec 5) :
    FreshA64.getX x.regs r.toNat = FreshA64.getX y.regs r.toNat := by
  by_cases h : r.toNat = 31
  · simp [FreshA64.getX,h]
  · have hlt : r.toNat < 31 := by have := r.isLt; omega
    simpa [FreshA64.getX,h] using obs.xregs ⟨r.toNat,hlt⟩

private theorem read_base {x y : FreshA64.State} (obs : ArchitecturalEq x y) (r : BitVec 5) :
    FreshA64.getBase x.regs x.sp r.toNat = FreshA64.getBase y.regs y.sp r.toNat := by
  by_cases h : r.toNat = 31
  · simp [FreshA64.getBase,h,obs.sp]
  · have hlt : r.toNat < 31 := by have := r.isLt; omega
    simpa [FreshA64.getBase,h] using obs.xregs ⟨r.toNat,hlt⟩

theorem effect_store {x y : FreshA64.State} (obs : ArchitecturalEq x y) (n m t : BitVec 5) (k : Bool) :
    let i := FreshA64.Instr.strReg t.toNat n.toNat m.toNat k
    FreshA64.eval i x.pc x.regs x.sp x.flags = FreshA64.eval i y.pc y.regs y.sp y.flags := by
  dsimp only
  simp only [FreshA64.eval,read_base obs,read_zr obs,obs.pc,obs.nzcv]

theorem successor_observations {x y : FreshA64.State} (obs : ArchitecturalEq x y)
    (n m t : BitVec 5) (k : Bool) :
    let i := FreshA64.Instr.strReg t.toNat n.toNat m.toNat k
    ArchitecturalEq (FreshA64.exec i x) (FreshA64.exec i y) := by
  dsimp only
  unfold FreshA64.exec
  rw [effect_store obs n m t k]
  exact ⟨rfl,obs.sp,rfl,obs.xregs,obs.qregs,congrArg (fun b => FreshA64.write64 b _ _) obs.bytes⟩

/-- Every native successor on the raw family is uniquely classified, also when
    instruction fetch halts or the data access faults. Halted states cannot step. -/
theorem original_step (p : CpuProgram O V) (s t : CpuState O V) (n m rt : BitVec 5)
    (k : BitVec 1) (image : s.mem.read32 s.pc = word n m rt k) :
    Step p s t ↔ s.status = .Running ∧
      t = (if s.pc.toNat % 4 = 0 ∧ s.mem.canExec s.pc 4 = true then
          execInstPure (instruction n m rt (k.getLsbD 0)) s else { s with status := .Halted }) := by
  by_cases valid : s.pc.toNat % 4 = 0 ∧ s.mem.canExec s.pc 4 = true
  · have fetch : p.fetchMem s.mem s.pc = some (instruction n m rt (k.getLsbD 0)) := by
      simp [CpuProgram.fetchMem,valid.1,valid.2,image,native_decode]
    rw [ite_eq_left valid]
    constructor
    · intro edge
      cases edge with
      | exec run found nsvc => rw [fetch,Option.some.injEq] at found; exact ⟨run, found ▸ rfl⟩
      | exec_svc run found _ => simp [fetch,instruction] at found
      | halt_unmapped run found => rw [fetch] at found; contradiction
    · rintro ⟨run,rfl⟩
      exact .exec run fetch (by simp [instruction])
  · have fetch : p.fetchMem s.mem s.pc = none := by
      by_cases a : s.pc.toNat % 4 = 0
      · have e : s.mem.canExec s.pc 4 = false := Bool.eq_false_iff.mpr (fun h => valid ⟨a,h⟩)
        simp [CpuProgram.fetchMem,a,e]
      · simp [CpuProgram.fetchMem,a]
    rw [ite_eq_right valid]
    constructor
    · intro edge
      cases edge with
      | exec _ found _ => rw [fetch] at found; contradiction
      | exec_svc _ found _ => rw [fetch] at found; contradiction
      | halt_unmapped run found => exact ⟨run,rfl⟩
    · rintro ⟨run,rfl⟩
      exact .halt_unmapped run fetch

/-- Exact checked step on an arbitrary related independent state. Fetch privilege,
    physical-width and optional data alignment are stated in architectural coordinates.
    All cases outside the guard have no independent successful successor. -/
theorem checked_step (d : CpuState O V) (x : FreshA64.State)
    (obs : ArchitecturalEq (FreshTransfer.project d) x) (align : Bool)
    (n m t : BitVec 5) (k : BitVec 1) (image : d.mem.read32 d.pc = word n m t k) :
    FreshA64.stepIn (translatedMap d.mem align) x =
      if d.pc.toNat % 4 = 0 ∧ d.pc.toNat+4 ≤ 2^48 ∧ d.mem.canExec d.pc 4 = true ∧
          n ≠ 31#5 ∧ (align = false ∨ (address d n m (k.getLsbD 0)).toNat % 8 = 0) ∧
          (address d n m (k.getLsbD 0)).toNat+8 ≤ 2^48 ∧
          d.mem.canWrite (address d n m (k.getLsbD 0)) 8 = true then
        some (FreshA64.exec (.strReg t.toNat n.toNat m.toNat (k.getLsbD 0)) x) else none := by
  have pc : x.pc = .ofBitVec d.pc := obs.pc.symm
  have code : FreshA64.fetch x.mem x.pc = .ofBitVec (word n m t k) := by
    apply UInt32.toBitVec_inj.mp
    rw [pc,←obs.bytes]
    exact (FreshTransfer.fetch_bytes d.mem d.pc).symm.trans image
  have st := congrArg FreshA64.Effect.store (effect_store obs n m t (k.getLsbD 0)).symm
  rw [projected_store] at st
  let F := x.pc.toNat % 4 != 0 || !FreshA64.permitted (translatedMap d.mem align).executable x.pc 4
  have fg : F = false ↔ d.pc.toNat % 4 = 0 ∧ d.pc.toNat + 4 ≤ 2^48 ∧ d.mem.canExec d.pc 4 = true := by
    simp [F,pc,executable_range]
  let W := FreshA64.storePermitted (translatedMap d.mem align)
    (some (.ofBitVec (address d n m (k.getLsbD 0)), .ofBitVec (d.readReg64 (Reg.fromZRBits t))))
  have wg := store_guard d.mem align (address d n m (k.getLsbD 0)) (d.readReg64 (Reg.fromZRBits t))
  change W = true ↔ _ at wg
  unfold FreshA64.stepIn
  rw [code,independent_decode]
  change (if F then none else _) = _
  cases hf : F with
  | true =>
    rw [ite_eq_left (rfl : true = true)]
    symm
    apply ite_eq_right
    rintro ⟨a,b,c,_⟩
    exact Bool.noConfusion (hf.symm.trans (fg.mpr ⟨a,b,c⟩))
  | false =>
    obtain ⟨pca,rng,fetch⟩ := fg.mp hf
    by_cases base : n = 31#5
    · simp [base]
    · simp only [Bool.false_eq_true,ite_false,ite_eq_right base]
      change (if FreshA64.storePermitted _ _ then some _ else none) = _
      rw [st]
      change (if W then some _ else none) = _
      cases hw : W with
      | true =>
        obtain ⟨ds,addr,grant⟩ := wg.mp hw
        rw [ite_eq_left (rfl : true = true),ite_eq_left (show _ from ⟨pca,rng,fetch,base,ds,addr,grant⟩)]
        rfl
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        symm
        apply ite_eq_right
        rintro ⟨_,_,_,_,ds,addr,grant⟩
        exact Bool.noConfusion (hw.symm.trans (wg.mpr ⟨ds,addr,grant⟩))

/-- A real one-step refinement for *all* original outcomes on the common normal
    domain. Independent entries may differ in their unused implementation indices. -/
theorem common_successors (p : CpuProgram O V) (d : CpuState O V) (x : FreshA64.State)
    (obs : ArchitecturalEq (FreshTransfer.project d) x) (align : Bool) (n m t : BitVec 5)
    (k : BitVec 1) (image : d.mem.read32 d.pc = word n m t k) (run : d.status = .Running)
    (fetchAlign : d.pc.toNat % 4 = 0) (fetchRange : d.pc.toNat+4 ≤ 2^48)
    (fetch : d.mem.canExec d.pc 4 = true) (base : n ≠ 31#5)
    (dataAlign : align = false ∨ (address d n m (k.getLsbD 0)).toNat % 8 = 0)
    (dataRange : (address d n m (k.getLsbD 0)).toNat+8 ≤ 2^48)
    (grant : d.mem.canWrite (address d n m (k.getLsbD 0)) 8 = true) :
    ∃ next y, (∀ q, Step p d q ↔ q = next) ∧
      FreshA64.stepIn (translatedMap d.mem align) x = some y ∧
      ArchitecturalEq (FreshTransfer.project next) y ∧
      next.status = .Running ∧ FreshTransfer.extra next = FreshTransfer.extra d ∧
      next.mem.perm = d.mem.perm := by
  let i := instruction n m t (k.getLsbD 0)
  let f := FreshA64.Instr.strReg t.toNat n.toNat m.toNat (k.getLsbD 0)
  obtain ⟨stepEq,side,permissions⟩ := granted_raw d n m t k base grant
  refine ⟨execInstPure i d,FreshA64.exec f x,?_,?_,?_,(congrArg Prod.fst side).trans run,side,permissions⟩
  · intro q
    rw [original_step p d q n m t k image,ite_eq_left (And.intro fetchAlign fetch),run]
    simp [i]
  · rw [checked_step d x obs align n m t k image,
         ite_eq_left (show _ from ⟨fetchAlign,fetchRange,fetch,base,dataAlign,dataRange,grant⟩)]
  · dsimp only [i,f]
    rw [stepEq]
    exact successor_observations obs n m t _
end LCMClosure.Store
