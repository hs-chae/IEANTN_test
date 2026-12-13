import ISAIndependent.Application.Model
import ISAIndependent.Lemmas

namespace FreshA64.Application

private theorem slot_room {j : Nat} (h : j < 512) : (slot j).toNat+8 < 2^64 := by
  rw [slot_nat h]; omega

private theorem code_byte_bound (j : Fin 41) (k : Nat) (hk : k < 4) :
    (base + (4*j.val).toUInt64 + k.toUInt64).toNat < 0x420008 := by
  have ha : 4*j.val < UInt64.size := by change _ < 2^64; omega
  have hb : k < UInt64.size := by change _ < 2^64; omega
  simp only [UInt64.toNat_add, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' ha,
    UInt64.toNat_ofNat_of_lt' hb, show base.toNat = 0x400000 by decide]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem codeStore (m : ByteMem) (c : CodeLoaded m) (j : Nat) (hj : j < 512) (p : Word) :
    CodeLoaded (write64 m (slot j) p) := by
  intro i
  have h (k : Nat) (hk : k < 4) :
      write64 m (slot j) p (base + (4*i.val).toUInt64 + k.toUInt64) =
        m (base + (4*i.val).toUInt64 + k.toUInt64) := by
    apply write64_outside
    apply separated (slot_room hj)
    left
    have := code_byte_bound i k hk
    rw [slot_nat hj]
    omega
  have h0 := h 0 (by decide)
  simp only [show (0 : Nat).toUInt64 = 0 by decide, UInt64.add_zero] at h0
  rw [← c i]
  unfold fetch
  erw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  rfl

def fill (m : ByteMem) (j : Nat) : List Nat → ByteMem
  | [] => m
  | p :: ps => fill (write64 m (slot j) p.toUInt64) (j+1) ps

theorem fill_frame (m : ByteMem) (j : Nat) (xs : List Nat) (cap : j+xs.length ≤ 512)
    (a : Word) (away : a.toNat < 0x420008+8*j ∨ 0x420008+8*(j+xs.length) ≤ a.toNat) :
    fill m j xs a = m a := by
  induction xs generalizing j m with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at cap away
    have hj : j < 512 := by omega
    rw [fill, ih _ _ (by omega) (by omega)]
    apply write64_outside
    apply separated (slot_room hj)
    rw [slot_nat hj]
    omega

theorem read_before (m : ByteMem) (j : Nat) (xs : List Nat) (cap : j+xs.length ≤ 512)
    (i : Nat) (hi : i < j) : read64 (fill m j xs) (slot i) = read64 m (slot i) := by
  have h (k : Nat) (hk : k < 8) : fill m j xs (slot i + k.toUInt64) = m (slot i + k.toUInt64) := by
    apply fill_frame _ _ _ cap
    left
    rw [slot_offset_nat (by omega) hk]
    omega
  have h0 := h 0 (by decide)
  simp only [show (0 : Nat).toUInt64 = 0 by decide, UInt64.add_zero] at h0
  unfold read64
  erw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide)]
  rfl

theorem fill_read (m : ByteMem) (j : Nat) (xs : List Nat) (cap : j+xs.length ≤ 512)
    (i : Nat) (hi : i < xs.length) : read64 (fill m j xs) (slot (j+i)) = xs[i].toUInt64 := by
  induction xs generalizing j m i with
  | nil => contradiction
  | cons p xs ih =>
    simp only [List.length_cons] at cap hi
    cases i with
    | zero =>
      simp only [Nat.add_zero, fill, List.getElem_cons_zero]
      rw [read_before _ _ _ (by omega) _ (by omega), read64_write64]
    | succ i =>
      simp only [fill, List.getElem_cons_succ]
      rw [show j+(i+1) = (j+1)+i by omega]
      apply ih
      omega

end FreshA64.Application
