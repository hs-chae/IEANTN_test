import G2Division

namespace G2Review
open Arm64 BinaryLCM BinaryLCM.Reference BinaryLCM.ASL LCMClosure LCMClosure.UnsignedDivision

/-- The surgical repair changes precisely those UDIV states whose old fetch
    succeeds beyond the selected 48-bit platform. All registers are arbitrary. -/
theorem discrepancy_iff (a : Reference.State) (n m d : BitVec 5)
    (raw : a.mem.fetch32 a.pc = word n m d) :
    divisionTick a ≠ UnsignedDivision.legacyTick a ↔
      a.pc.extractLsb' 0 2 = 0 ∧ a.mem.accessible .fetch a.pc 4 = true ∧ Platform.fitsPA a.pc 4 = false := by
  obtain ⟨sel,f⟩ := fields n m d
  rw [repair_iff,UnsignedDivision.legacyTick]
  unfold Reference.State.fetch
  by_cases ok : a.pc.extractLsb' 0 2 = 0 ∧ a.mem.accessible .fetch a.pc 4 = true
  · simp [ok,raw,executeFetched,sel,f,source_value]
  · rw [ite_eq_right ok]
    cases Platform.fitsPA a.pc 4 <;> simp
    exact fun low => Bool.eq_false_iff.mpr fun fetch => ok ⟨low,fetch⟩

/-- Enumerate every architectural aligned PC exactly once by its word index. -/
def address (j : Fin (2^62)) : Reference.Address := BitVec.ofNat 64 (4*j.val)

theorem address_val (j : Fin (2^62)) : (address j).toNat = 4*j.val := by
  have bound := j.isLt
  exact Nat.mod_eq_of_lt (by omega)

theorem address_unique (a : Reference.Address) (aligned : a.toNat % 4 = 0) :
    ∃! j : Fin (2^62), address j = a := by
  have hi := a.isLt
  let j : Fin (2^62) := ⟨a.toNat/4,by omega⟩
  refine ⟨j,BitVec.eq_of_toNat_eq (by rw [address_val]; change 4*(a.toNat/4) = a.toNat; omega),?_⟩
  intro k eq
  have h := congrArg BitVec.toNat eq
  rw [address_val] at h
  apply Fin.ext; change k.val = a.toNat/4; omega

theorem address_bad (j : Fin (2^62)) :
    Platform.fitsPA (address j) 4 = false ↔ 2^46 ≤ j.val := by
  unfold Platform.fitsPA
  change decide ((address j).toNat + 4 ≤ 2^48) = false ↔ _
  rw [address_val,decide_eq_false_iff_not]
  omega

theorem indexed_disagreement (a : Reference.State) (atIndex : Fin (2^62))
    (pc : a.pc = address atIndex) (perm : a.mem.accessible .fetch a.pc 4 = true)
    (n m d : BitVec 5) (raw : a.mem.fetch32 a.pc = word n m d) :
    divisionTick a ≠ UnsignedDivision.legacyTick a ↔ 2^46 ≤ atIndex.val := by
  have bits : a.pc.extractLsb' 0 2 = 0 := by
    rw [←BitVec.toNat_inj]
    change a.pc.toNat % 4 = 0
    rw [pc,address_val]; omega
  rw [discrepancy_iff a n m d raw]
  simp only [bits,perm,true_and]
  rw [pc,address_bad]

/-- Realize any prescribed word at this PC as four physical bytes, preserving
    every input register and every byte outside that interval. -/
def install (a : Reference.State) (pc : Address) (w : BitVec 32) : Reference.State :=
  let m : Reference.Memory := {a.mem with protection := fun _ => some ⟨true,false,true⟩}
  {a with pc := pc, mem := AslClosure.Ports.writeBytes m pc (w.zeroExtend 64) 4}

theorem install_word (a : Reference.State) (pc : Address) (w : BitVec 32) :
    (install a pc w).mem.fetch32 pc = w := by
  unfold install Memory.fetch32
  rw [←AslClosure.Ports.read_bytes_eq]
  simp (disch := decide) only [AslClosure.Ports.readBytes,AslClosure.Ports.byte_at]
  bv_decide

theorem realized_discrepancy (a : Reference.State) (j : Fin (2^62)) (n m d : BitVec 5) :
    let v := install a (address j) (word n m d)
    divisionTick v ≠ UnsignedDivision.legacyTick v ↔ 2^46 ≤ j.val := by
  exact indexed_disagreement _ j rfl rfl n m d (install_word ..)

def highIndices : {j : Fin (2^62) // 2^46 ≤ j.val} ≃ Fin (2^62 - 2^46) where
  toFun j := ⟨j.val.val - 2^46,by have h := j.val.isLt; have h' := j.property; omega⟩
  invFun k := ⟨⟨k.val + 2^46,by have h := k.isLt; omega⟩,by change 2^46 ≤ k.val + 2^46; omega⟩
  left_inv := by intro j; apply Subtype.ext; apply Fin.ext; have h := j.property; simp; omega
  right_inv := by intro k; apply Fin.ext; simp

theorem discrepancy_count :
    Fintype.card {j : Fin (2^62) // 2^46 ≤ j.val} = 4611615649683210240 :=
  (Fintype.card_congr highIndices).trans (by rw [Fintype.card_fin]; decide)

/-- Count the disagreements of the actual two dispatch functions after installing
    each chosen UDIV encoding. The register input stays universally quantified. -/
theorem realized_count (a : Reference.State) (n m d : BitVec 5) :
    Nat.card {j : Fin (2^62) //
      let v := install a (address j) (word n m d)
      divisionTick v ≠ UnsignedDivision.legacyTick v} = 4611615649683210240 := by
  let e := Equiv.subtypeEquivRight (fun j : Fin (2^62) => realized_discrepancy a j n m d)
  exact (Nat.card_congr e).trans ((Nat.card_eq_fintype_card).trans discrepancy_count)

#print axioms realized_count
#print axioms discrepancy_iff
#print axioms discrepancy_count
end G2Review
