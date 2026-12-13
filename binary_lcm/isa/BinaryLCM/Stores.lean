/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Memory

namespace BinaryLCM
open Arm64

/-- Fetch and write permissions required at the routine interface. -/
structure Layout (m : Ram) : Prop where
  fetch : ∀ i : Fin 41, program.fetchMem m (site i) = some (instruction i)
  writable : ∀ i : Fin 512, m.canWrite (slot i) 8 = true

theorem initial_layout : Layout initialMemory := ⟨initial_fetch, initial_writable⟩

private theorem perm_write_byte (m : Ram) (a b : Word) (v : BitVec 8) :
    (m.write8 a v).perm b = m.perm b := by
  by_cases h : b = a
  · subst b
    simp only [Mem.write8, Mem.perm]
    cases m.cells a with
    | none => rfl
    | some pair =>
      rcases pair with ⟨p, val⟩
      cases p <;> rfl
  · simp [Mem.write8, Mem.perm, h]

private theorem perms_write_word (m : Ram) (a b v : Word) :
    (m.write64 a v).perm b = m.perm b := by
  simp only [Mem.write64, perm_write_byte]

private theorem allPerm_write_word (m : Ram) (a v : Word) (p : Option Perm → Bool)
    (b : Word) (k : Nat) : (m.write64 a v).allPerm p b k = m.allPerm p b k := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => simp only [Mem.allPerm, perms_write_word, ih]

private theorem byte_write_ne (m : Ram) (a b : Word) (v : BitVec 8) (h : b ≠ a) :
    (m.write8 a v).read8 b = m.read8 b := by simp [Mem.read8, Mem.write8, h]

private theorem byte_write_eq (m : Ram) (a : Word) (v : BitVec 8) :
    (m.write8 a v).read8 a = v := by simp [Mem.read8, Mem.write8]

private theorem byte_write_word_far (m : Ram) (a b v : Word)
    (h : ∀ k : Fin 8, b ≠ a + BitVec.ofNat 64 k) :
    (m.write64 a v).read8 b = m.read8 b := by
  dsimp only [Mem.write64]
  rw [byte_write_ne _ _ _ _ (show b ≠ a + 7#64 from h 7)]
  rw [byte_write_ne _ _ _ _ (show b ≠ a + 6#64 from h 6)]
  rw [byte_write_ne _ _ _ _ (show b ≠ a + 5#64 from h 5)]
  rw [byte_write_ne _ _ _ _ (show b ≠ a + 4#64 from h 4)]
  rw [byte_write_ne _ _ _ _ (show b ≠ a + 3#64 from h 3)]
  rw [byte_write_ne _ _ _ _ (show b ≠ a + 2#64 from h 2)]
  rw [byte_write_ne _ _ _ _ (show b ≠ a + 1#64 from h 1)]
  rw [byte_write_ne _ _ _ _ (show b ≠ a + 0#64 from h 0)]

private theorem slot_offset_toNat {i k : Nat} (hi : i < 512) (hk : k < 8) :
    (slot i + BitVec.ofNat 64 k).toNat = 0x420008 + 8*i + k := by
  simp only [slot, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem site_offset_toNat (i : Fin 41) {k : Nat} (hk : k < 4) :
    (site i + BitVec.ofNat 64 k).toNat = 0x400000 + 4*i + k := by
  have h : (i : Nat) ≠ 41 := Nat.ne_of_lt i.isLt
  simp only [site, h, ite_false, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := i.isLt
  omega

private theorem append_congr {x x' : BitVec n} {y y' : BitVec m}
    (hx : x = x') (hy : y = y') : x ++ y = x' ++ y' := hx ▸ hy ▸ rfl

private theorem fetch_write (m : Ram) (i : Fin 41) (j : Fin 512) (v : Word) :
    program.fetchMem (m.write64 (slot j) v) (site i) = program.fetchMem m (site i) := by
  have hb (k : Fin 4) : (m.write64 (slot j) v).read8 (site i + BitVec.ofNat 64 k) =
      m.read8 (site i + BitVec.ofNat 64 k) := by
    apply byte_write_word_far
    intro t he
    have := congrArg BitVec.toNat he
    rw [slot_offset_toNat j.isLt t.isLt, site_offset_toNat i k.isLt] at this
    have := i.isLt
    have := k.isLt
    omega
  have hr : (m.write64 (slot j) v).read32 (site i) = m.read32 (site i) := by
    unfold Mem.read32
    exact append_congr (append_congr (append_congr (hb 3) (hb 2)) (hb 1)) (hb 0)
  have hw : (m.write64 (slot j) v).canExec (site i) 4 = m.canExec (site i) 4 :=
    allPerm_write_word _ _ _ _ _ _
  simp only [CpuProgram.fetchMem, hw, hr]

theorem write_slot {m : Ram} (h : Layout m) (i : Fin 512) (v : Word) :
    Layout (m.write64 (slot i) v) :=
  ⟨fun j => (fetch_write m j i v).trans (h.fetch j),
   fun j => (allPerm_write_word m (slot i) v _ (slot j) 8).trans (h.writable j)⟩

private theorem byte_write_ite (m : Ram) (a b : Word) (v : BitVec 8) :
    (m.write8 a v).read8 b = if b = a then v else m.read8 b := by
  by_cases he : b = a
  · subst b
    simp [byte_write_eq]
  · simp [he, byte_write_ne]

/-- The eight little-endian bytes at the precise output location reconstitute the stored word. -/
theorem read_written_word (m : Ram) (a v : Word) : (m.write64 a v).read64 a = v := by
  simp only [Mem.read64, Mem.write64, byte_write_ite, BitVec.add_right_inj,
    BitVec.reduceEq, ite_false, ite_true]
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact BitVec.extractLsb'_eq_self

private theorem read_other_slot (m : Ram) {i j : Nat} (hi : i < 512) (hj : j < 512)
    (hne : i ≠ j) (v : Word) : (m.write64 (slot i) v).read64 (slot j) = m.read64 (slot j) := by
  have hb (k : Fin 8) : (m.write64 (slot i) v).read8 (slot j + BitVec.ofNat 64 k) =
      m.read8 (slot j + BitVec.ofNat 64 k) := by
    apply byte_write_word_far
    intro t he
    have he' := congrArg BitVec.toNat he
    rw [slot_offset_toNat hi t.isLt, slot_offset_toNat hj k.isLt] at he'
    have := t.isLt
    have := k.isLt
    omega
  exact append_congr (append_congr (append_congr (append_congr (append_congr
    (append_congr (append_congr (hb 7) (hb 6)) (hb 5)) (hb 4)) (hb 3)) (hb 2)) (hb 1)) (hb 0)

/-- Chronological address/value events for uint64_t words at consecutive output slots. -/
def sequentialStores (xs : List Nat) (start : Nat := 0) : List Store :=
  (xs.zipIdx start).map (fun (p, i) => (slot i, BitVec.ofNat 64 p))

def storeResult (m : Ram) (ws : List Store) : Ram :=
  ws.foldl (fun ram w => ram.write64 w.1 w.2) m

private theorem unit_meta_readable (m : Ram) (a : Word) : m.metaReadable a = true := by
  unfold Mem.metaReadable
  cases m.cells a with
  | none => rfl
  | some pair =>
    rcases pair with ⟨p, val⟩
    cases p <;> rfl

private theorem unit_range_meta_readable (m : Ram) (a : Word) (n : Nat) :
    m.allMetaReadable a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Mem.allMetaReadable, unit_meta_readable, ih, Bool.and_self]

/-- Stores leave architectural read permissions unchanged, including at all returned words. -/
theorem storeResult_canRead (m : Ram) (writes : List Store) (a : Word) (n : Nat) :
    (storeResult m writes).canRead a n = m.canRead a n := by
  induction writes generalizing m with
  | nil => rfl
  | cons w ws ih =>
    change (storeResult (m.write64 w.1 w.2) ws).canRead a n = _
    rw [ih]
    simp only [Mem.canRead, unit_range_meta_readable, allPerm_write_word]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem initial_readable : ∀ i : Fin 512, initialMemory.canRead (slot i) 8 = true :=
  by decide +kernel

private theorem write_sequence_preserves_prefix (m : Ram) (xs : List Nat) (start j : Nat)
    (hc : start + xs.length ≤ 512) (hj : j < start) :
    (storeResult m (sequentialStores xs start)).read64 (slot j) = m.read64 (slot j) := by
  induction xs generalizing m start with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at hc
    change (storeResult (m.write64 (slot start) (BitVec.ofNat 64 x))
      (sequentialStores xs (start+1))).read64 (slot j) = _
    rw [ih _ _ (by omega) (by omega)]
    exact read_other_slot _ (by omega) (by omega) (by omega) _

private theorem read_sequence (m : Ram) (xs : List Nat) (start j : Nat)
    (hc : start + xs.length ≤ 512) (hj : j < xs.length) :
    (storeResult m (sequentialStores xs start)).read64 (slot (start+j)) = BitVec.ofNat 64 xs[j] := by
  induction xs generalizing m start j with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.length_cons] at hc hj
    change (storeResult (m.write64 (slot start) (BitVec.ofNat 64 x))
      (sequentialStores xs (start+1))).read64 (slot (start+j)) = _
    cases j with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      rw [write_sequence_preserves_prefix _ _ _ _ (by omega) (by omega), read_written_word]
    | succ j =>
      rw [show start + (j+1) = start+1+j by omega]
      exact ih _ _ j (by omega) (by omega)

/-- An actual word read at each returned index is the corresponding prime-sized word. -/
theorem output_readback (m : Ram) (xs : List Nat) (hc : xs.length ≤ 512) (i : Fin xs.length) :
    (storeResult m (sequentialStores xs)).read64 (slot i) = BitVec.ofNat 64 xs[i.val] := by
  simpa only [Nat.zero_add] using read_sequence m xs 0 i (by omega) i.isLt

end BinaryLCM
