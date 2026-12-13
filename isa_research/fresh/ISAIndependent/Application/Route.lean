import ISAIndependent.Application.Outer
import ISAIndependent.Application.Memory

namespace FreshA64.Application

def terminal (p : Word) := condHolds 2 (subFlags p 89693)
def capacityTest (j : Nat) := condHolds 3 (subFlags (j+1).toUInt64 512)

/-- The proof-carrying route gives the result of every candidate search and
both branches following a store, including the first return. -/
inductive Rows : Nat → Word → List Nat → Prop
  | last {j lo p} (cap : j < 512) (a : Accept lo p.toUInt64) (stopAt : terminal p.toUInt64 = true) :
      Rows j lo [p]
  | more {j lo p ps} (cap : j < 512) (a : Accept lo p.toUInt64)
      (go : terminal p.toUInt64 = false) (space : capacityTest j = true)
      (tail : Rows (j+1) p.toUInt64 ps) : Rows j lo (p::ps)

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

private theorem output (o : State) (m : ByteMem) (c : CodeLoaded m)
    (j : Nat) (lo p d q : Word) (f : Flags) (hj : j < 512) :
    Path (view o 0x400084 (outer j lo p d q) f m)
      (view o (if terminal p then 0x4000a0 else 0x400094)
        (outer (j+1) lo p d q) (subFlags p 89693) (write64 m (slot j) p)) := by
  have c' := codeStore m c j hj p
  refine (ins33 _ _ _ _ c).trans ?_
  refine (ins34 o (outer j lo p d q) (subFlags p 89693) m c ⟨j, hj, address j⟩).trans ?_
  change Path (view o _ _ _ (write64 m ((0x420008 : Word) + (j.toUInt64 <<< 3)) p)) _
  rw [address]
  refine (ins35 _ _ _ _ c').trans ?_
  change Path (view o _ (Regs.mk (j.toUInt64 + 1) _ _ _ _ _ _) _ _) _
  rw [inc]
  exact ins36 _ _ _ _ c'

theorem rows_sound (o : State) (j : Nat) (lo : Word) (ps : List Nat) (w : Rows j lo ps)
    (m : ByteMem) (c : CodeLoaded m) (n d q : Word) (f : Flags) :
    ∃ r f', r.count = (j+ps.length).toUInt64 ∧ Path (view o 0x400020 (outer j lo n d q) f m)
      (view o stop r f' (fill m j ps)) := by
  induction w generalizing n d q f m with
  | @last j lo p cap a endAt =>
    obtain ⟨dd, qq, ff, path⟩ := reach_store o m c j lo n d q p.toUInt64 f a
    have write := output o m c j lo p.toUInt64 dd qq ff cap
    simp only [endAt, ite_true] at write
    have ret := ins40 o (outer (j+1) lo p.toUInt64 dd qq) (subFlags p.toUInt64 89693) _ (codeStore m c j cap p.toUInt64)
    exact ⟨_, _, rfl, path.trans (write.trans ret)⟩
  | @more j lo p ps cap a go space _ ih =>
    obtain ⟨dd, qq, ff, path⟩ := reach_store o m c j lo n d q p.toUInt64 f a
    have write := output o m c j lo p.toUInt64 dd qq ff cap
    simp only [go, Bool.false_eq_true, ite_false] at write
    have c' := codeStore m c j cap p.toUInt64
    have nextPath : Path (view o 0x400094 (outer (j+1) lo p.toUInt64 dd qq)
          (subFlags p.toUInt64 89693) (write64 m (slot j) p.toUInt64))
        (view o (if capacityTest j then 0x400020 else 0x4000a0)
          (outer (j+1) p.toUInt64 p.toUInt64 dd qq)
          (subFlags (j+1).toUInt64 512) (write64 m (slot j) p.toUInt64)) :=
      (ins37 _ _ _ _ c').trans ((ins38 _ _ _ _ c').trans (ins39 _ _ _ _ c'))
    simp only [space, ite_true] at nextPath
    obtain ⟨r, f', count, tail⟩ := ih _ c' _ dd qq _
    exact ⟨r, f', by rw [count]; congr 1; simp; omega, path.trans (write.trans (nextPath.trans tail))⟩

end FreshA64.Application
