import ASL.MemoryRelation
import BinaryLCM.Producer

namespace BinaryLCM.Reference
open Arm64

def projectFlags (f : PState) : Flags := ⟨f.n,f.z,f.c,f.v⟩
def realizeFlags (f : Flags) : PState := ⟨f.n,f.z,f.c,f.v⟩

def project (s : Cpu) : State :=
  ⟨s.pc,s.regs.regs,s.sp,projectFlags s.pstate,projectMemory s.mem,
    s.vregs.regs,s.fpsr,s.tpidrEl0,s.dit⟩

/-- Every live reference state may be used as a caller. The exclusive store
    schedule is unobservable in this fragment, which has no exclusive instructions. -/
def realize (a : State) : Cpu where
  pc := a.pc
  regs := ⟨a.x⟩
  sp := a.sp
  pstate := realizeFlags a.flags
  mem := realizeMemory a.mem
  vregs := ⟨a.vregs⟩
  fpsr := a.fpsr
  tpidrEl0 := a.tpidrEl0
  dit := a.dit
  os := ()

def Related (a : State) (s : Cpu) := a = project s ∧ s.status = .Running

@[simp] theorem project_realize (a : State) : project (realize a) = a := by
  unfold project realize
  simp only [project_realizeMemory]
  rfl

theorem related_realize (a : State) : Related a (realize a) := ⟨(project_realize a).symm,rfl⟩

@[simp] theorem readX_project (s : Cpu) (i : Register) :
    (project s).readX i = s.readReg64 (.gpr i) := by
  by_cases h : i = 31#5 <;> simp [State.readX, project, CpuState.readReg64, h, RegFile.read]
@[simp] theorem readW_project (s : Cpu) (i : Register) :
    (project s).readW i = s.readReg32 (.gpr i) := by simp [State.readW, CpuState.readReg32]
@[simp] theorem project_writeX (s : Cpu) (i : Register) (v : BitVec 64) :
    project (s.writeReg64 (.gpr i) v) = (project s).writeX i v := by
  by_cases h : i = 31#5 <;> simp [State.writeX, project, CpuState.writeReg64, h, RegFile.write]
@[simp] theorem project_writeW (s : Cpu) (i : Register) (v : BitVec 32) :
    project (s.writeReg32 (.gpr i) v) = (project s).writeW i v := project_writeX ..
@[simp] theorem project_zr (s : Cpu) (v : BitVec 64) :
    project (s.writeReg64 .xzr v) = project s := rfl
@[simp] theorem project_advance (s : Cpu) :
    project s.advancePC = (project s).advance := rfl
@[simp] theorem project_setPC (s : Cpu) (t : Address) :
    project (s.setPC t) = (project s).setPC t := rfl
@[simp] theorem project_setFlags (s : Cpu) (f : PState) :
    project (s.setPState f) = (project s).writeFlags (projectFlags f) := rfl
@[simp] theorem project_store64 (s : Cpu) (a v : BitVec 64) :
    project (s.setMem (s.mem.write64 a v)) = (project s).store64 a v := by
  simp only [CpuState.setMem, State.store64, project, project_write64]

/-- Independent caller contract reads the actual instruction words and guards
    from the reference byte array. All remaining caller fields are arbitrary. -/
structure ValidEntry (a : State) : Prop where
  pc : a.pc = 0x400000#64
  lr : a.readX 30 = 0x410020#64
  x0 : a.readX 0 = 3273#64
  x1 : a.readX 1 = 89693#64
  x2 : a.readX 2 = 125#64
  x3 : a.readX 3 = 512#64
  x4 : a.readX 4 = 0x420008#64
  code : ∀ i : Fin 41, a.mem.fetch32 (site i) = loadedWord i
  execute : ∀ i : Fin 41, a.mem.accessible .fetch (site i) 4 = true
  writable : ∀ i : Fin 512, a.mem.accessible .write (slot i) 8 = true
  readable : ∀ i : Fin 512, a.mem.accessible .read (slot i) 8 = true

set_option maxRecDepth 4096 in
theorem initialWords : ∀ i : Fin 41, initialMemory.read32 (site i) = loadedWord i := by decide

theorem valid_project_iff (s : Cpu) (running : s.status = .Running) :
    ValidEntry (project s) ↔ BinaryLCM.ValidEntry s := by
  constructor
  · intro h
    exact ⟨running,h.pc,h.lr,h.x0,h.x1,h.x2,h.x3,h.x4,
      fun i => (load32_project s.mem (site i)).symm.trans ((h.code i).trans (initialWords i).symm),
      fun i => (accessible_fetch_project s.mem (site i) 4).symm.trans (h.execute i),
      fun i => (accessible_write_project s.mem (slot i) 8).symm.trans (h.writable i),
      fun i => (accessible_read_project s.mem (slot i) 8).symm.trans (h.readable i)⟩
  · intro h
    exact ⟨h.pc,h.lr,h.x0,h.x1,h.x2,h.x3,h.x4,
      fun i => (load32_project s.mem (site i)).trans ((h.code i).trans (initialWords i)),
      fun i => (accessible_fetch_project s.mem (site i) 4).trans (h.execute i),
      fun i => (accessible_write_project s.mem (slot i) 8).trans (h.writable i),
      fun i => (accessible_read_project s.mem (slot i) 8).trans (h.readable i)⟩

theorem valid_realize {a : State} (h : ValidEntry a) : BinaryLCM.ValidEntry (realize a) :=
  (valid_project_iff _ rfl).mp ((project_realize a).symm ▸ h)

theorem initialEntry : ValidEntry (project initialCpu) :=
  (valid_project_iff _ initialCpu_valid.running).mpr initialCpu_valid

def readback (a : State) : List Nat :=
  (List.range (a.readX 0).toNat).map (fun i => (a.mem.read64 (slot i)).toNat)

@[simp] theorem readback_project (s : Cpu) : readback (project s) = BinaryLCM.readback s := by
  unfold readback BinaryLCM.readback
  change (List.range (s.regs.regs 0#5).toNat).map _ = _
  simp only [project,load64_project]

structure PreservesABI (a b : State) : Prop where
  sp : b.sp = a.sp
  gpr : ∀ i : Register, 19 ≤ i.toNat → b.readX i = a.readX i
  vregs : b.vregs = a.vregs

theorem abi_project {s t : Cpu} (h : BinaryLCM.PreservesABI s t) :
    PreservesABI (project s) (project t) := by
  refine ⟨h.sp, fun i hi => ?_, congrArg VRegFile.regs h.vregs⟩
  simp only [State.readX, project, h.gpr i hi]

def storeResult (m : Memory) (ws : List Store) : Memory :=
  ws.foldl (fun b w => b.write64 w.1 w.2) m

@[simp] theorem project_storeResult (m : Ram) (ws : List Store) :
    projectMemory (BinaryLCM.storeResult m ws) = storeResult (projectMemory m) ws := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    simpa only [BinaryLCM.storeResult, storeResult, List.foldl_cons, applyStore,
      project_write64] using ih (m.write64 w.1 w.2)

end BinaryLCM.Reference
