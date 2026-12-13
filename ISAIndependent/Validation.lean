import ISAIndependent.Image

namespace FreshA64

private def signed64 (u : Nat) : Int :=
  if u < 2^63 then (u : Int) else (u : Int) - 2^64

/-- Unbounded integer AddWithCarry with the second input complemented and carry-in one. -/
def referenceSub (a b : Word) : Flags :=
  let x := a.toNat
  let y := 2^64 - 1 - b.toNat
  let z := x + y + 1
  let r := z % 2^64
  ⟨decide (2^63 ≤ r), decide (r = 0), decide (r ≠ z),
    decide (signed64 r ≠ signed64 x + signed64 y + 1)⟩

theorem subFlags_reference (a b : Word) : subFlags a b = referenceSub a b := by
  have ha := a.toNat_lt_size
  have hb := b.toNat_lt_size
  change a.toNat < 18446744073709551616 at ha
  change b.toNat < 18446744073709551616 at hb
  simp only [subFlags, referenceSub, negative, Flags.mk.injEq, UInt64.le_iff_toNat_le,
    UInt64.toNat_sub, signed64]
  have hz : (a-b == 0) = decide ((a-b).toNat = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact UInt64.toNat_inj.symm
  rw [hz, UInt64.toNat_sub]
  simp only [UInt64.reduceToNat, Nat.reducePow, Int.reducePow, Nat.reduceSub, decide_eq_decide]
  refine ⟨by omega, by omega, by omega, ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq]
  repeat' split
  all_goals omega


private def effectProbes : Bool := Id.run do
  let r : RegFile := fun n => if n == 0 then 0 else if n == 1 then 1 else ~~~0
  let go := fun i => eval i 0x2000 r 0x1000 ⟨false, true, false, true⟩
  return [
    (go (.umulh 4 2 3)).regWrite == some (4, 0xfffffffffffffffe),
    (go (.udiv 4 2 0)).regWrite == some (4, 0),
    (go (.udiv 4 2 2)).regWrite == some (4, 1),
    (go (.madd 4 1 2 1)).regWrite == some (4, 0),
    (go (.msub 4 1 2 0)).regWrite == some (4, 1),
    (go (.addImm 31 31 16)).spWrite == some 0x1010,
    (go (.subsReg 31 31 31)).regWrite.isNone,
    (go (.subsReg 31 31 31)).flags == ⟨false, true, true, false⟩,
    (go (.subsImm 31 31 0x1001)).flags == ⟨true, false, false, false⟩,
    (go (.cbz 31 0xfffffffffffffffc)).next == 0x1ffc,
    (go (.bCond 0 16)).next == 0x2010,
    (go (.bCond 1 16)).next == 0x2004,
    (go (.bCond 15 16)).next == 0x2010,
    (go (.ret 1)).next == 1,
    (go (.strReg 31 1 2 true)).store == some (0xfffffffffffffff9, 0),
    decode 0x52c00020 == none,
    decode 0xea000000 == none,
    decode 0x54ffffff == none,
    decode 0x8b000000 == none,
    decode 0xf8206beb == none,
    decode 0xd65f03c1 == none,
    decode 0xffffffff == none
  ].all id

theorem instruction_edges : effectProbes = true := by decide +kernel

theorem permission_edges :
    permitted (fun _ => true) ((2^48 : Nat)-4).toUInt64 4 = true ∧
    permitted (fun _ => true) ((2^48 : Nat)-3).toUInt64 4 = false ∧
    permitted (fun a => a != 19) 16 4 = false ∧
    storePermitted ⟨fun _ => true, fun _ => true, fun _ => true, true⟩ (some (9, 0)) = false :=
  by decide +kernel

end FreshA64
