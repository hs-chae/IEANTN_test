import ASL.Architecture
import BinaryLCM.Memory

namespace BinaryLCM.Reference
open Arm64

def projectionProtection (p : Perm) : Protection := ⟨p.r, p.w, p.x⟩

def projectMemory (m : Ram) : Memory :=
  ⟨m.read8, fun a => (m.perm a).map projectionProtection⟩

def realizeMemory (m : Memory) : Ram :=
  Mem.ofFn m.byte (fun a => (m.protection a).map (fun p => ⟨p.read,p.write,p.execute⟩))

@[simp] theorem project_realizeMemory (m : Memory) : projectMemory (realizeMemory m) = m := by
  apply Memory.ext
  · rfl
  · funext a
    simp only [projectMemory, realizeMemory, Mem.ofFn, Mem.perm]
    cases m.protection a <;> rfl

private theorem access_project (m : Ram) (mode : Memory.Access) (a : Address) (n : Nat) :
    (projectMemory m).accessible mode a n = m.allPerm
      (fun p => Memory.permits mode (p.map projectionProtection)) a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [Memory.accessible, Mem.allPerm, ih]; rfl

private theorem all_meta_true (m : Ram) (a : Address) (n : Nat) :
    m.allMetaReadable a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Mem.allMetaReadable, ih, Bool.and_true]
    unfold Mem.metaReadable
    split <;> rfl

private theorem permit_read (p : Option Perm) :
    Memory.permits .read (p.map projectionProtection) = p.r := by cases p <;> rfl
private theorem permit_write (p : Option Perm) :
    Memory.permits .write (p.map projectionProtection) = (p.w && !p.x) := by cases p <;> rfl
private theorem permit_fetch (p : Option Perm) :
    Memory.permits .fetch (p.map projectionProtection) = p.x := by cases p <;> rfl

@[simp] theorem accessible_read_project (m : Ram) (a : Address) (n : Nat) :
    (projectMemory m).accessible .read a n = m.canRead a n := by
  simp only [access_project, permit_read, Mem.canRead, all_meta_true, Bool.and_true]
@[simp] theorem accessible_write_project (m : Ram) (a : Address) (n : Nat) :
    (projectMemory m).accessible .write a n = m.canWrite a n := by
  simp only [access_project, permit_write, Mem.canWrite]
@[simp] theorem accessible_fetch_project (m : Ram) (a : Address) (n : Nat) :
    (projectMemory m).accessible .fetch a n = m.canExec a n := by
  simp only [access_project, permit_fetch, Mem.canExec]

private theorem zeroPrefix (b : BitVec 8) : 0#0 ++ b = b := by
  exact BitVec.append_of_zero_width 0#0 b rfl

@[simp] theorem load32_project (m : Ram) (a : Address) :
    (projectMemory m).fetch32 a = m.read32 a := by
  simp only [Memory.fetch32, Memory.loadLE, Mem.read32, projectMemory, BitVec.add_assoc,
    BitVec.add_zero, BitVec.reduceAdd]
  simp [zeroPrefix]

@[simp] theorem load64_project (m : Ram) (a : Address) :
    (projectMemory m).read64 a = m.read64 a := by
  simp only [Memory.read64, Memory.loadLE, Mem.read64, projectMemory, BitVec.add_assoc,
    BitVec.add_zero, BitVec.reduceAdd]
  simp [zeroPrefix]

@[simp] theorem project_write8 (m : Ram) (a : Address) (v : BitVec 8) :
    projectMemory (m.write8 a v) = (projectMemory m).writeByte a v := by
  apply Memory.ext
  · funext p
    by_cases h : p = a <;> simp [h, projectMemory, Mem.read8, Mem.write8, Memory.writeByte]
  · funext p
    by_cases h : p = a
    · subst p
      simp [projectMemory, Mem.perm, Mem.write8, Memory.writeByte]
      cases h : m.cells a with
      | none => rfl
      | some pv => obtain ⟨p, b⟩ := pv; cases p <;> rfl
    · simp [projectMemory, Mem.perm, Mem.write8, Memory.writeByte, h]

@[simp] theorem project_write64 (m : Ram) (a : Address) (v : BitVec 64) :
    projectMemory (m.write64 a v) = (projectMemory m).write64 a v := by
  simp only [Mem.write64, Memory.write64, Memory.storeLE, project_write8]

end BinaryLCM.Reference
