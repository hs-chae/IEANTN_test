import WordBus

namespace HOLBridge.DeepMind

theorem address_coordinate (a : BitVec 64) (i : BitVec 3) :
    (laneAddress a i).toNat = (a.toNat + i.toNat) % 18446744073709551616 := by
  change (a.toNat + (i.setWidth 64).toNat) % (2 ^ 64) = _
  rw [BitVec.toNat_setWidth_of_le (by decide : 3 ≤ 64)]

theorem value_coordinate (v : BitVec 64) (i : BitVec 3) :
    (laneValue v i).toNat = v.toNat / 2 ^ (8 * i.toNat) % 256 := by
  simp [laneValue, Nat.shiftRight_eq_div_pow]

theorem word_coordinate (w : Nat) :
    (∀ x : BitVec w, BitVec.ofNat w x.toNat = x) ∧
    (∀ n, n < 2 ^ w → (BitVec.ofNat w n).toNat = n) :=
  ⟨fun x => by apply BitVec.eq_of_toNat_eq; exact Nat.mod_eq_of_lt x.isLt,
   fun _ h => Nat.mod_eq_of_lt h⟩

#print axioms address_coordinate
#print axioms value_coordinate
end HOLBridge.DeepMind
