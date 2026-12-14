import AslClosure.PhysicalBytes
import AslClosure.StageAccess
import ASL.PlatformMemory
import ASL.MemoryRelation

namespace AslClosure.Ports.Tables
open BinaryLCM BinaryLCM.Reference

/-- A 25-bit TTBR0 VA, 4-KiB granule and 48-bit PA start at level 2.
The L2 and L3 structures reside in two separate privileged physical pages. -/
def root : Address := 0x6000000
def last : Address := 0x6001000

def codeLeaf : BitVec 64 := 0x4004c3
def lowLeaf : BitVec 64 := 0x40000000420443
def highLeaf : BitVec 64 := 0x40000000421443

/-- Contents of the privileged table storage, indexed by aligned physical
address. Unpopulated descriptor slots contain an invalid (zero) entry. -/
def word (a : Address) : BitVec 64 :=
  if a == root + 16 then last ||| 3 else
  if a == last then codeLeaf else
  if a == last + 256 then lowLeaf else
  if a == last + 264 then highLeaf else 0

def owns (a : Address) : Bool := a.toNat / 4096 == root.toNat / 4096 ||
  a.toNat / 4096 == last.toNat / 4096

def physical (m : Memory) : Memory :=
  {m with byte := fun a =>
    if owns a then
      let address : Address := BitVec.ofNat 64 (a.toNat / 8 * 8)
      (word address).extractLsb' (8*(a.toNat % 8)) 8
    else m.byte a}

theorem outside (m : Memory) (a : Address) (h : owns a = false) : (physical m).byte a = m.byte a := by
  simp [physical,h]

def fetch (m : Memory) (a : Address) : BitVec 64 := readBytes (physical m) a 8

private def tableOnly : Memory := ⟨fun _ => 0,fun _ => none⟩

private theorem read_owned (m : Memory) (a : Address) (n : Nat)
    (h : ∀ i, i < n → owns (a + BitVec.ofNat 64 i) = true) :
    (physical m).loadLE a n = (physical tableOnly).loadLE a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have base : owns a = true := by simpa using h 0 (Nat.zero_lt_succ _)
    have tail : ∀ i, i < n → owns ((a+1) + BitVec.ofNat 64 i) = true := by
      intro i hi
      convert h (i+1) (by omega) using 2
      simp only [BitVec.ofNat_add,BitVec.add_assoc]
      rw [BitVec.add_comm (1 : BitVec 64)]
      rfl
    simp only [Memory.loadLE]
    rw [ih (a+1) tail]
    simp [physical,base]

private def offsets : Fin 4 → Address := ![root+16,last,last+256,last+264]
private def entries : Fin 4 → BitVec 64 := ![last ||| 3,codeLeaf,lowLeaf,highLeaf]

private theorem owns_slots : ∀ j : Fin 4, ∀ i : Fin 8, owns (offsets j + BitVec.ofNat 64 i) = true := by decide +kernel
private theorem expected : ∀ j : Fin 4, (physical tableOnly).read64 (offsets j) = entries j := by decide +kernel

/-- The earlier hardware byte-array port, operating on each of the four real
descriptor locations, returns the complete 64-bit table entry. -/
theorem read_entries (m : Memory) (j : Fin 4) : fetch m (offsets j) = entries j := by
  rw [fetch,read_bytes_eq]
  exact (read_owned m _ _ (fun i hi => owns_slots j ⟨i,hi⟩)).trans (expected j)

theorem fetch_root (m : Memory) : fetch m (root+16) = last ||| 3 := read_entries m 0
theorem fetch_code (m : Memory) : fetch m last = codeLeaf := read_entries m 1
theorem fetch_low (m : Memory) : fetch m (last+256) = lowLeaf := read_entries m 2
theorem fetch_high (m : Memory) : fetch m (last+264) = highLeaf := read_entries m 3

end AslClosure.Ports.Tables
