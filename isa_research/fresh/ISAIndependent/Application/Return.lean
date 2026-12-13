import ISAIndependent.Application.Certificate

namespace FreshA64.Application

set_option maxRecDepth 65536

/-- Words observed through the returned count and buffer address. -/
def readback (s : State) : List Nat :=
  (List.range (s.regs 0).toNat).map fun i => (read64 s.mem (slot i)).toNat

structure Returned (s t : State) : Prop where
  path : Path s t
  pc : t.pc = stop
  count : t.regs 0 = 454
  sp : t.sp = s.sp
  simd : t.simd = s.simd
  registers : ∀ k, k ≠ 0 → (k < 8 ∨ 13 < k) → t.regs k = s.regs k
  frame : ∀ a : Word, a.toNat < 0x420008 ∨ 0x420008 + 8*454 ≤ a.toNat → t.mem a = s.mem a
  code : CodeLoaded t.mem
  values : ∀ i (hi : i < expected.length), (read64 t.mem (slot i)).toNat = expected[i]
  buffer : readback t = expected

theorem expected_length : expected.length = 454 := by decide +kernel

private theorem expectedFits : ∀ n ∈ expected, n < 2^64 := by decide +kernel

private theorem register_frame (s : State) (e : Entry s) (r : Regs) (k : Nat) (hk : k ≠ 0)
    (hw : k < 8 ∨ 13 < k) : r.file s.regs k = s.regs k := by
  obtain ⟨_, _, _, h1, h2, h3, h4, h30⟩ := e
  by_cases k1 : k = 1
  · subst k; exact h1.symm
  by_cases k2 : k = 2
  · subst k; exact h2.symm
  by_cases k3 : k = 3
  · subst k; exact h3.symm
  by_cases k4 : k = 4
  · subst k; exact h4.symm
  by_cases k30 : k = 30
  · subst k; exact h30.symm
  have hs (v : Nat) (l : 8 ≤ v) (h : v ≤ 13) : k ≠ v := by omega
  simp [Regs.file, hk, k1,k2,k3,k4,k30, hs 8 (by decide) (by decide),
    hs 9 (by decide) (by decide), hs 10 (by decide) (by decide),
    hs 11 (by decide) (by decide), hs 12 (by decide) (by decide), hs 13 (by decide) (by decide)]

theorem machine_returns (s : State) (e : Entry s) : ∃ t, Returned s t := by
  obtain ⟨r, f, count, path⟩ := rows_sound s 0 3273 expected checked_rows s.mem e.2.1
    (s.regs 11) (s.regs 12) (s.regs 13) (subFlags 3273 89693)
  let t := view s stop r f (fill s.mem 0 expected)
  have cap : 0+expected.length ≤ 512 := by rw [expected_length]; decide
  have cnt : t.regs 0 = 454 := by change r.count = _; rw [count, expected_length]; rfl
  have vals (i : Nat) (hi : i < expected.length) : (read64 t.mem (slot i)).toNat = expected[i] := by
    change (read64 (fill s.mem 0 expected) (slot i)).toNat = expected[i]
    have h := fill_read s.mem 0 expected cap i hi
    rw [Nat.zero_add] at h
    rw [h]
    exact UInt64.toNat_ofNat_of_lt' (expectedFits _ (List.getElem_mem hi))
  have untouched (a : Word) (h : a.toNat < 0x420008 ∨ 0x420008+8*454 ≤ a.toNat) :
      t.mem a = s.mem a := by
    apply fill_frame _ _ _ cap
    simpa only [Nat.zero_add, Nat.mul_zero, Nat.add_zero, expected_length] using h
  have loaded (m : ByteMem) (j : Nat) (ps : List Nat) (cap' : j+ps.length ≤ 512)
      (c : CodeLoaded m) : CodeLoaded (fill m j ps) := by
    induction ps generalizing m j with
    | nil => exact c
    | cons p ps ih =>
      simp only [List.length_cons] at cap'
      exact ih _ _ (by omega) (codeStore m c j (by omega) p.toUInt64)
  refine ⟨t, (bootstrap s e).trans path, rfl, cnt, rfl, rfl,
    register_frame s e r, untouched, loaded _ _ _ cap e.2.1, vals, ?_⟩
  apply List.ext_getElem
  · simp [readback, cnt, expected_length]
  · intro i hi hi'
    simpa [readback] using vals i hi'

theorem Returned.checkedRead {s t : State} (h : Returned s t)
    (p : FlatMap) (hp : MappingOK p) (i : Nat) (hi : i < expected.length) :
    read64In p t (slot i) = some expected[i].toUInt64 := by
  have bound : i < 512 := by rw [expected_length] at hi; omega
  have align : (slot i).toNat % 8 = 0 := by rw [slot_nat bound]; omega
  have eo := h.values i hi
  have eq := congrArg UInt64.ofNat eo
  simp only [UInt64.ofNat_toNat] at eq
  simp [read64In, align, hp.read i bound, eq, Nat.toUInt64]

end FreshA64.Application
