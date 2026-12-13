import ISAIndependent.Application

namespace FreshA64.Application

set_option maxRecDepth 65536

/-- Canonical concrete caller. Its initial scratch registers, flags and uninitialized
output take one possible value admitted by the universal caller theorem. -/
def canonicalEntry : State where
  pc := base
  regs := fun k => match k with
    | 0 => 3273 | 1 => 89693 | 2 => 125 | 3 => 512 | 4 => 0x420008 | 30 => stop | _ => 0
  sp := 0x430000
  flags := ⟨false,false,false,false⟩
  mem := producerMem
  simd := fun _ => 0

theorem canonicalEntry_ok : Entry canonicalEntry :=
  ⟨rfl, image_code, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem runToIn_mono (p : FlatMap) (target : Word) (fuel extra : Nat) (s t : State)
    (h : runToIn p target fuel s = some t) : runToIn p target (fuel+extra) s = some t := by
  induction fuel generalizing s with
  | zero =>
    by_cases ret : s.pc = target
    · simp [runToIn, ret] at h
      subst t
      cases extra <;> simp [runToIn, ret]
    · simp [runToIn, ret] at h
  | succ n ih =>
    by_cases ret : s.pc = target
    · simp [runToIn, ret] at h
      subst t
      rw [show n+1+extra = (n+extra)+1 by omega]
      simp [runToIn, ret]
    · simp only [runToIn, beq_iff_eq, ret, ite_false] at h
      cases hs : stepIn p s with
      | none => simp [hs] at h
      | some u =>
        simp [hs] at h
        rw [show n+1+extra = (n+extra)+1 by omega]
        simp [runToIn, ret, hs, ih u h]

theorem runToIn_unique (p : FlatMap) (target : Word) (s t u : State) (a b : Nat)
    (ha : runToIn p target a s = some t) (hb : runToIn p target b s = some u) : t = u := by
  have h1 := runToIn_mono p target a b s t ha
  have h2 := runToIn_mono p target b a s u hb
  rw [Nat.add_comm b a, h1] at h2
  exact Option.some.inj h2

theorem every_successful_return (s : State) (e : Entry s) (p : FlatMap) (ok : MappingOK p) :
    ∃ t, Returned s t ∧ (∃ fuel, runToIn p stop fuel s = some t) ∧
      (∀ f u, runToIn p stop f s = some u → u = t) ∧
      ∀ i : Fin 454, read64In p t (slot i.val) = some expected[i.val]!.toUInt64 := by
  obtain ⟨t, h⟩ := machine_returns s e
  obtain ⟨k, hk⟩ := h.path.terminatesIn h.pc p ok
  refine ⟨t, h, ⟨k,hk⟩, fun f u hu => runToIn_unique p stop s u t f k hu hk, ?_⟩
  intro i
  have hi : i.val < expected.length := by rw [expected_length]; exact i.isLt
  simpa only [getElem!_pos expected i.val hi] using h.checkedRead p ok i.val hi

end FreshA64.Application
