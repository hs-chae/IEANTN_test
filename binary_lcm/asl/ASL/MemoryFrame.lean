import ASL.Relation

namespace BinaryLCM.Reference
open Arm64

/-- Raw code-image invariant, suitable for a decoder independent of the
    application instruction datatype. -/
structure CodeImage (m : Ram) : Prop where
  words : ∀ i : Fin 41, m.read32 (site i) = loadedWord i
  exec : ∀ i : Fin 41, m.canExec (site i) 4 = true

theorem codeImage_entry {s : Cpu} (h : BinaryLCM.ValidEntry s) : CodeImage s.mem :=
  ⟨fun i => (h.code i).trans (initialWords i),h.execute⟩

private theorem byte_after (m : Memory) (a b : Address) (v : BitVec 64) (n : Nat)
    (h : ∀ k < n, b ≠ a + BitVec.ofNat 64 k) : (m.storeLE a v n).byte b = m.byte b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.storeLE,Memory.writeByte,if_neg (h n (by omega))]
    exact ih (fun k hk => h k (by omega))

private theorem slot_separate (i : Fin 41) (j : Fin 512) (k : Fin 4) (t : Nat) (ht : t < 8) :
    site i + BitVec.ofNat 64 k ≠ slot j + BitVec.ofNat 64 t := by
  intro h
  have he := congrArg BitVec.toNat h
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  have hn : (i : Nat) ≠ 41 := Nat.ne_of_lt hi
  simp only [site,slot,hn,ite_false,BitVec.toNat_add,BitVec.toNat_ofNat] at he
  omega

theorem read32_write_slot (m : Ram) (i : Fin 41) (j : Fin 512) (v : BitVec 64) :
    (m.write64 (slot j) v).read32 (site i) = m.read32 (site i) := by
  have hb (k : Fin 4) : (m.write64 (slot j) v).read8 (site i + BitVec.ofNat 64 k) =
      m.read8 (site i + BitVec.ofNat 64 k) := by
    change (projectMemory (m.write64 (slot j) v)).byte _ = (projectMemory m).byte _
    rw [project_write64]
    apply byte_after
    exact slot_separate i j k
  unfold Mem.read32
  rw [show (m.write64 (slot j) v).read8 (site i + 3#64) = _ from hb 3,
      show (m.write64 (slot j) v).read8 (site i + 2#64) = _ from hb 2,
      show (m.write64 (slot j) v).read8 (site i + 1#64) = _ from hb 1,
      show (m.write64 (slot j) v).read8 (site i + 0#64) = _ from hb 0]
  rfl

private theorem access_ext {m n : Memory} (h : m.protection = n.protection)
    (mode : Memory.Access) (a : Address) (k : Nat) :
    m.accessible mode a k = n.accessible mode a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp only [Memory.accessible,h,ih]

private theorem protect_storeLE (m : Memory) (a v : BitVec 64) (n : Nat) :
    (m.storeLE a v n).protection = m.protection := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem codeImage_write_slot {m : Ram} (h : CodeImage m) (i : Fin 512) (v : BitVec 64) :
    CodeImage (m.write64 (slot i) v) := by
  refine ⟨fun j => (read32_write_slot ..).trans (h.words j), fun j => ?_⟩
  rw [← accessible_fetch_project, project_write64,
    access_ext (protect_storeLE (projectMemory m) (slot i) v 8), accessible_fetch_project]
  exact h.exec j

theorem codeImage_emit {m : Ram} (h : CodeImage m) (e : Option Store)
    (valid : ∀ w ∈ e.toList, ∃ i : Fin 512, w.1 = slot i) :
    CodeImage (e.toList.foldl applyStore m) := by
  cases e with
  | none => exact h
  | some w =>
    obtain ⟨i, he⟩ := valid w (by simp)
    simpa [applyStore, he] using codeImage_write_slot h i w.2

theorem site_aligned : ∀ i : Fin 41, (site i).extractLsb' 0 2 = 0 := by decide
set_option maxRecDepth 4096 in
theorem slot_aligned : ∀ i : Fin 512, (slot i).extractLsb' 0 3 = 0 := by decide

theorem fetch_project_at {s : Cpu} (i : Fin 41) (im : CodeImage s.mem) (hp : s.pc = site i) :
    (project s).fetch = some (loadedWord i) := by
  simp only [State.fetch,project,hp,site_aligned,accessible_fetch_project,im.exec,
    and_self,ite_true,load32_project,im.words]

end BinaryLCM.Reference
