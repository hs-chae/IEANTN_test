import ASL.Architecture
import Mathlib.Tactic

namespace AslClosure.Ports
open BinaryLCM.Reference

/-- Simultaneous byte-array update. Every individual target byte is selected by its
unsigned modular distance from the base address. The mapping is preserved. -/
def writeBytes (m : Memory) (a : Address) (v : BitVec 64) (n : Nat) : Memory :=
  {m with byte := fun p =>
    let i := (p-a).toNat
    if i < n then v.extractLsb' (8*i) 8 else m.byte p}

theorem at_index (a p : Address) (n : Nat) (h : n < 2^64) :
    p = a + BitVec.ofNat 64 n ↔ (p-a).toNat = n := by
  constructor
  · intro h'
    subst p
    rw [show a + BitVec.ofNat 64 n - a = BitVec.ofNat 64 n by bv_omega]
    exact Nat.mod_eq_of_lt h
  · intro hp
    have h' : p-a = BitVec.ofNat 64 n := BitVec.eq_of_toNat_eq (hp.trans (Nat.mod_eq_of_lt h).symm)
    bv_omega

theorem write_bytes_eq (m : Memory) (a : Address) (v : BitVec 64) (n : Nat) (hn : n ≤ 2^64) :
    writeBytes m a v n = m.storeLE a v n := by
  induction n with
  | zero => simp [writeBytes,Memory.storeLE]
  | succ n ih =>
    have h : n < 2^64 := by omega
    rw [Memory.storeLE,← ih (by omega)]
    apply Memory.ext
    · funext p
      by_cases hp : p = a + BitVec.ofNat 64 n
      · have hd := (at_index a p n h).1 hp
        simp only [writeBytes,Memory.writeByte,hd,ite_eq_left (Nat.lt_succ_self n),ite_eq_left hp]
      · have hd := mt (at_index a p n h).2 hp
        by_cases hi : (p-a).toNat < n
        · simp only [writeBytes,Memory.writeByte,ite_eq_right hp,ite_eq_left hi,ite_eq_left (Nat.lt_trans hi (Nat.lt_succ_self _))]
        · have hj : ¬ (p-a).toNat < n+1 := by omega
          simp only [writeBytes,Memory.writeByte,ite_eq_right hp,ite_eq_right hi,ite_eq_right hj]
    · rfl

/-- Build a word by placing each byte above the previously packed bytes.
This uses a fixed base at every recursive step. -/
def readBytes (m : Memory) (a : Address) : (n : Nat) → BitVec (8*n)
  | 0 => 0
  | n+1 => (m.byte (a + BitVec.ofNat 64 n) ++ readBytes m a n).cast (by omega)

theorem read_low (m : Memory) (a : Address) (n : Nat) :
    readBytes m a (n+1) = readBytes m (a+1) n ++ m.byte a := by
  induction n generalizing a with
  | zero => simp [readBytes]; bv_decide
  | succ n ih =>
    rw [readBytes,ih,readBytes]
    have addr : a + BitVec.ofNat 64 (n+1) = (a+1) + BitVec.ofNat 64 n := by bv_omega
    rw [addr]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_cast,BitVec.getLsbD_append]
    repeat' split <;> try omega
    all_goals first | rfl | (congr 1; omega)


theorem read_bytes_eq (m : Memory) (a : Address) (n : Nat) :
    readBytes m a n = m.loadLE a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [read_low,Memory.loadLE,ih]

theorem byte_at (m : Memory) (a : Address) (v : BitVec 64) (n i : Nat)
    (hi : i < n) (hn : n ≤ 2^64) :
    (writeBytes m a v n).byte (a + BitVec.ofNat 64 i) = v.extractLsb' (8*i) 8 := by
  have off := (at_index a (a + BitVec.ofNat 64 i) i (by omega)).mp rfl
  simp only [writeBytes,off,ite_eq_left hi]

theorem frame_byte (m : Memory) (a p : Address) (v : BitVec 64) (n : Nat)
    (outside : n ≤ (p-a).toNat) : (writeBytes m a v n).byte p = m.byte p := by
  simp only [writeBytes,ite_eq_right (Nat.not_lt_of_le outside)]

theorem read_after_write (m : Memory) (a : Address) (v : BitVec 64) :
    readBytes (writeBytes m a v 8) a 8 = v := by
  simp (disch := decide) only [readBytes,byte_at]
  bv_decide

end AslClosure.Ports
