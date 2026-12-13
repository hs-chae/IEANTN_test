import ISAIndependent.Application.Search

namespace FreshA64.Application

def outer (j : Nat) (lo n d q : Word) : Regs := ⟨j.toUInt64,lo,126,0xffffffffffffffff,n,d,q⟩
def highProduct (lo : Word) : Word := ((126*lo.toNat) >>> 64).toUInt64
def upper (lo : Word) : Word := (0xffffffffffffffff + lo*126) / 125

def Accept (lo p : Word) : Prop :=
  lo ≠ 0 ∧ condHolds 1 (subFlags 0 (highProduct lo)) = false ∧
  condHolds 2 (subFlags lo (upper lo)) = false ∧
  descend 64 lo (upper lo) = some p

instance (lo p : Word) : Decidable (Accept lo p) := inferInstanceAs (Decidable (_ ∧ _))

theorem reach_store (o : State) (m : ByteMem) (c : CodeLoaded m)
    (j : Nat) (lo n d q p : Word) (f : Flags) (a : Accept lo p) :
    ∃ d' q' f', Path (view o 0x400020 (outer j lo n d q) f m)
      (view o 0x400084 (outer j lo p d' q') f' m) := by
  obtain ⟨hl, hh, hr, hd⟩ := a
  have prefixPath : Path (view o 0x400020 (outer j lo n d q) f m)
      (view o 0x400048 (outer j lo (upper lo) d q) (subFlags lo (upper lo)) m) := by
    refine (ins8 _ _ _ _ c).trans ?_
    refine (ins9 _ _ _ _ c).trans ?_
    refine (ins10 _ _ _ _ c).trans ?_
    change Path (view o (if lo == 0 then _ else _) _ _ _) _
    simp only [beq_iff_eq, hl, ite_false]
    refine (ins11 _ _ _ _ c).trans ?_
    refine (ins12 _ _ _ _ c).trans ?_
    refine (ins13 _ _ _ _ c).trans ?_
    change Path (view o (if condHolds 1 (subFlags 0 (highProduct lo)) then _ else _) _ _ _) _
    rw [hh]
    refine (ins14 _ _ _ _ c).trans ?_
    refine (ins15 _ _ _ _ c).trans ?_
    refine (ins16 _ _ _ _ c).trans ?_
    refine (ins17 _ _ _ _ c).trans ?_
    change Path (view o (if condHolds 2 (subFlags lo (upper lo)) then _ else _) _ _ _) _
    rw [hr]
    exact .refl _
  obtain ⟨d', q', f', path⟩ := descend_sound o (outer j lo n d q) m c
    64 (upper lo) d q _ p hd
  exact ⟨_, _, _, prefixPath.trans path⟩

theorem bootstrap (o : State) (e : Entry o) :
    Path o (view o 0x400020 (outer 0 3273 (o.regs 11) (o.regs 12) (o.regs 13))
      (subFlags 3273 89693) o.mem) := by
  have c := e.2.1
  conv => lhs; rw [← initial_view o e]
  refine (ins0 _ _ _ _ c).trans ?_
  refine (ins1 _ _ _ _ c).trans ?_
  refine (ins2 _ _ _ _ c).trans ?_
  refine (ins3 _ _ _ _ c).trans ?_
  refine (ins4 _ _ _ _ c).trans ?_
  refine (ins5 _ _ _ _ c).trans ?_
  refine (ins6 _ _ _ _ c).trans ?_
  exact ins7 _ _ _ _ c

end FreshA64.Application
