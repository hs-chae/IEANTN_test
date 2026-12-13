import ISAIndependent.Semantics

namespace FreshA64

theorem write64_outside (mem : ByteMem) (base val a : Word) (h : 8 ≤ (a-base).toNat) :
    write64 mem base val a = mem a := by
  simp [write64, Nat.not_lt.mpr h]

theorem read64_write64 (mem : ByteMem) (base val : Word) :
    read64 (write64 mem base val) base = val := by
  have same (k : Word) : base + k - base = k := by
    apply UInt64.toBitVec_inj.mp
    change base.toBitVec + k.toBitVec - base.toBitVec = k.toBitVec
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have zero : base - base = 0 := by
    apply UInt64.toBitVec_inj.mp
    simp
  simp [read64, write64, same, zero, byteAt]
  apply UInt64.toBitVec_inj.mp
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (start₂ := 56) (start₁ := 48) (len₁ := 8) rfl]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (start₂ := 48) (start₁ := 40) (len₁ := 8) rfl]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (start₂ := 40) (start₁ := 32) (len₁ := 8) rfl]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (start₂ := 32) (start₁ := 24) (len₁ := 8) rfl]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (start₂ := 24) (start₁ := 16) (len₁ := 8) rfl]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (start₂ := 16) (start₁ := 8) (len₁ := 8) rfl]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (start₂ := 8) (start₁ := 0) (len₁ := 8) rfl]
  exact BitVec.extractLsb'_eq_self

theorem eval_congr_regs (i : Instr) (pc : Word) (r r' : RegFile) (sp sp' : Word) (f : Flags)
    (hr : ∀ k, k ∈ readRegs i → k ≠ 31 → r k = r' k)
    (hs : usesSP i = true → sp = sp') :
    eval i pc r sp f = eval i pc r' sp' f := by
  have hx (k) (hk : k ∈ readRegs i) : getX r k = getX r' k := by
    by_cases he : k = 31
    · simp [getX, he]
    · simp [getX, he, hr k hk he]
  have hb (k) (hk : k ∈ readRegs i) (hu : k = 31 → usesSP i = true) :
      getBase r sp k = getBase r' sp' k := by
    by_cases he : k = 31
    · simp [getBase, he, hs (hu he)]
    · simp [getBase, he, hr k hk he]
  cases i with
  | orr d n m =>
    simp only [eval]
    rw [hx n (by simp [readRegs]),
        hx m (by simp [readRegs])]
  | subsReg d n m =>
    simp only [eval]
    rw [hx n (by simp [readRegs]),
        hx m (by simp [readRegs])]
  | addImm d n k =>
    simp only [eval]
    rw [hb n (by simp [readRegs]) (by simp [usesSP])]
  | subImm d n k =>
    simp only [eval]
    rw [hb n (by simp [readRegs]) (by simp [usesSP])]
  | subsImm d n k =>
    simp only [eval]
    rw [hb n (by simp [readRegs]) (by simp [usesSP])]
  | movWide d k => rfl
  | umulh d n m =>
    simp only [eval]
    rw [hx n (by simp [readRegs]),
        hx m (by simp [readRegs])]
  | madd d n m a =>
    simp only [eval]
    rw [hx n (by simp [readRegs]),
        hx m (by simp [readRegs]),
        hx a (by simp [readRegs])]
  | msub d n m a =>
    simp only [eval]
    rw [hx n (by simp [readRegs]),
        hx m (by simp [readRegs]),
        hx a (by simp [readRegs])]
  | udiv d n m =>
    simp only [eval]
    rw [hx n (by simp [readRegs]),
        hx m (by simp [readRegs])]
  | bCond cc k => rfl
  | cbz t k =>
    simp only [eval]
    rw [hx t (by simp [readRegs])]
  | b k => rfl
  | strReg t n m scaled =>
    simp only [eval]
    rw [hx t (by simp [readRegs]),
        hx m (by simp [readRegs]),
        hb n (by simp [readRegs]) (by simp [usesSP])]
  | ret n =>
    simp only [eval]
    rw [hx n (by simp [readRegs])]

end FreshA64
