import ISAIndependent.Core

namespace FreshA64.Application

def slot (j : Nat) : Word := (0x420008 + 8*j).toUInt64

theorem slot_nat {j : Nat} (h : j < 512) :
    (slot j).toNat = 0x420008 + 8*j := by
  simp only [slot, Nat.toUInt64, UInt64.toNat_ofNat', Nat.reducePow]
  apply Nat.mod_eq_of_lt
  omega

theorem slot_offset_nat {j k : Nat} (hj : j < 512) (hk : k < 8) :
    (slot j + k.toUInt64).toNat = 0x420008 + 8*j + k := by
  rw [UInt64.toNat_add, slot_nat hj]
  rw [show k.toUInt64.toNat = k by
    apply UInt64.toNat_ofNat_of_lt'
    change k < 2^64
    omega]
  apply Nat.mod_eq_of_lt
  omega

theorem separated {a b : Word} (hb : b.toNat + 8 < 2^64)
    (h : a.toNat < b.toNat ∨ b.toNat+8 ≤ a.toNat) : 8 ≤ (a-b).toNat := by
  rw [UInt64.toNat_sub]
  have ha := a.toNat_lt
  have hb' := b.toNat_lt
  rcases h with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have eq : 2^64 - b.toNat + a.toNat = (a.toNat-b.toNat) + 2^64 := by omega
    rw [eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

end FreshA64.Application
