import Scheduled

namespace RoundFourteen
open FreshA64 FreshA64.Application
set_option maxRecDepth 65536
set_option linter.unusedSimpArgs false

theorem measured_store (o : State) (m : ByteMem) (c : CodeLoaded m)
    (j : Nat) (lo n d q p : Word) (f : Flags) (a : Accept lo p) :
    ∃ d' q' f', Walk (rowLog lo) (view o 0x400020 (outer j lo n d q) f m)
      (view o 0x400084 (outer j lo p d' q') f' m) := by
  obtain ⟨hl, hh, hr, hd⟩ := a
  have prefixPath : Walk [⟨.bound,0xffffffffffffffff + lo*126,125⟩] (view o 0x400020 (outer j lo n d q) f m)
      (view o 0x400048 (outer j lo (upper lo) d q) (subFlags lo (upper lo)) m) := by
    refine (ins8 _ _ _ _ c).trans ?_
    refine (ins9 _ _ _ _ c).trans ?_
    refine (ins10 _ _ _ _ c).trans ?_
    change Walk _ (view o (if lo == 0 then _ else _) _ _ _) _
    simp only [beq_iff_eq, hl, ite_false]
    refine (ins11 _ _ _ _ c).trans ?_
    refine (ins12 _ _ _ _ c).trans ?_
    refine (ins13 _ _ _ _ c).trans ?_
    change Walk _ (view o (if condHolds 1 (subFlags 0 (highProduct lo)) then _ else _) _ _ _) _
    rw [hh]
    refine (ins14 _ _ _ _ c).trans ?_
    refine (ins15 o (outer j lo (0xffffffffffffffff + lo*126) d q) _ m c).trans ?_
    refine (ins16 _ _ _ _ c).trans ?_
    refine (ins17 _ _ _ _ c).trans ?_
    change Walk _ (view o (if condHolds 2 (subFlags lo (upper lo)) then _ else _) _ _ _) _
    rw [hr]
    exact .refl _
  obtain ⟨d', q', f', path⟩ := measured_desc o (outer j lo n d q) m c
    64 (upper lo) d q _ p hd
  exact ⟨_, _, _, prefixPath.trans path⟩

theorem measured_boot (o : State) (e : Entry o) :
    Walk [] o (view o 0x400020 (outer 0 3273 (o.regs 11) (o.regs 12) (o.regs 13))
      (subFlags 3273 89693) o.mem) := by
  have c := e.2.1
  conv => arg 2; rw [← initial_view o e]
  refine (ins0 _ _ _ _ c).trans ?_
  refine (ins1 _ _ _ _ c).trans ?_
  refine (ins2 _ _ _ _ c).trans ?_
  refine (ins3 _ _ _ _ c).trans ?_
  refine (ins4 _ _ _ _ c).trans ?_
  refine (ins5 _ _ _ _ c).trans ?_
  refine (ins6 _ _ _ _ c).trans ?_
  exact ins7 _ _ _ _ c

private theorem address (j : Nat) :
    (0x420008 : Word) + (j.toUInt64 <<< 3) = slot j := by
  unfold slot
  simp only [Nat.toUInt64, UInt64.ofNat_add, UInt64.ofNat_mul]
  have shift (v : Word) : v <<< 3 = 8*v := by
    apply UInt64.toBitVec_inj.mp
    change v.toBitVec <<< (3 : BitVec 64) = 8*v.toBitVec
    rw [BitVec.shiftLeft_eq', BitVec.shiftLeft_eq_mul_twoPow]
    rw [BitVec.mul_comm]
    rfl
  rw [shift]
  rfl

private theorem inc (j : Nat) : j.toUInt64+1 = (j+1).toUInt64 := by
  simp only [Nat.toUInt64, UInt64.ofNat_add]
  rfl

private theorem measured_output (o : State) (m : ByteMem) (c : CodeLoaded m)
    (j : Nat) (lo p d q : Word) (f : Flags) (hj : j < 512) :
    Walk [] (view o 0x400084 (outer j lo p d q) f m)
      (view o (if terminal p then 0x4000a0 else 0x400094)
        (outer (j+1) lo p d q) (subFlags p 89693) (write64 m (slot j) p)) := by
  have c' := codeStore m c j hj p
  refine (ins33 _ _ _ _ c).trans ?_
  refine (ins34 o (outer j lo p d q) (subFlags p 89693) m c ⟨j, hj, address j⟩).trans ?_
  change Walk [] (view o _ _ _ (write64 m ((0x420008 : Word) + (j.toUInt64 <<< 3)) p)) _
  rw [address]
  refine (ins35 _ _ _ _ c').trans ?_
  change Walk [] (view o _ (Regs.mk (j.toUInt64 + 1) _ _ _ _ _ _) _ _) _
  rw [inc]
  exact ins36 _ _ _ _ c'

theorem measured_rows (o : State) (j : Nat) (lo : Word) (ps : List Nat) (w : Rows j lo ps)
    (m : ByteMem) (c : CodeLoaded m) (n d q : Word) (f : Flags) :
    ∃ r f', r.count = (j+ps.length).toUInt64 ∧ Walk (rowsLog lo ps) (view o 0x400020 (outer j lo n d q) f m)
      (view o stop r f' (fill m j ps)) := by
  induction w generalizing n d q f m with
  | @last j lo p cap a endAt =>
    obtain ⟨dd, qq, ff, path⟩ := measured_store o m c j lo n d q p.toUInt64 f a
    have write := measured_output o m c j lo p.toUInt64 dd qq ff cap
    simp only [endAt, ite_true] at write
    have ret := ins40 o (outer (j+1) lo p.toUInt64 dd qq) (subFlags p.toUInt64 89693) _ (codeStore m c j cap p.toUInt64)
    exact ⟨_, _, rfl, by simpa [rowsLog,fill] using path.trans (write.trans ret)⟩
  | @more j lo p ps cap a go space _ ih =>
    obtain ⟨dd, qq, ff, path⟩ := measured_store o m c j lo n d q p.toUInt64 f a
    have write := measured_output o m c j lo p.toUInt64 dd qq ff cap
    simp only [go, Bool.false_eq_true, ite_false] at write
    have c' := codeStore m c j cap p.toUInt64
    have nextPath : Walk [] (view o 0x400094 (outer (j+1) lo p.toUInt64 dd qq)
          (subFlags p.toUInt64 89693) (write64 m (slot j) p.toUInt64))
        (view o (if capacityTest j then 0x400020 else 0x4000a0)
          (outer (j+1) p.toUInt64 p.toUInt64 dd qq)
          (subFlags (j+1).toUInt64 512) (write64 m (slot j) p.toUInt64)) :=
      (ins37 _ _ _ _ c').trans ((ins38 _ _ _ _ c').trans (ins39 _ _ _ _ c'))
    simp only [space, ite_true] at nextPath
    obtain ⟨r, f', count, tail⟩ := ih _ c' _ dd qq _
    exact ⟨r, f', by rw [count]; congr 1; simp; omega, path.trans (write.trans (nextPath.trans tail))⟩


theorem measured_return (s : State) (entry : Entry s) :
    ∃ t, Walk (rowsLog 3273 expected) s t ∧ t.pc=stop := by
  obtain ⟨r,f,_,path⟩ := measured_rows s 0 3273 expected checked_rows s.mem entry.2.1
    (s.regs 11) (s.regs 12) (s.regs 13) (subFlags 3273 89693)
  exact ⟨_,(measured_boot s entry).trans path,rfl⟩

end RoundFourteen
