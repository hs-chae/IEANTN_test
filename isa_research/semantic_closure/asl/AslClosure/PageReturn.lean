import AslClosure.StagePages

namespace AslClosure.Ports.Pages
open BinaryLCM BinaryLCM.Reference

/-- Use the three whole pages from process entry. Every caller data byte,
register and architectural control outside the memory protection map is retained. -/
def enter (s : State) : State := {s with mem := withPages s.mem}

private theorem read_write_page (a : Address) :
    Memory.permits .write (permissions a) = true →
    Memory.permits .read (permissions a) = true := by
  unfold permissions
  dsimp only
  split
  · decide
  · split <;> decide

private theorem read_of_write (m : Memory) (a : Address) (n : Nat)
    (hw : (withPages m).accessible .write a n = true) :
    (withPages m).accessible .read a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Memory.accessible,Bool.and_eq_true] at hw ⊢
    exact ⟨read_write_page a hw.1,ih (a+1) hw.2⟩

theorem entry_valid (s : State) (h : ValidEntry s) : ValidEntry (enter s) :=
  ⟨h.pc,h.lr,h.x0,h.x1,h.x2,h.x3,h.x4,
   fun i => (read_same s.mem (site i) 4).trans (h.code i),
   fetch_mapped s.mem,store_mapped s.mem,
   fun i => read_of_write s.mem _ _ (store_mapped s.mem i)⟩

theorem stores_through (m : Memory) (writes : List Store) :
    Reference.storeResult (withPages m) writes = withPages (Reference.storeResult m writes) := by
  induction writes generalizing m with
  | nil => rfl
  | cons w ws ih =>
    change Reference.storeResult ((withPages m).write64 w.1 w.2) ws = _
    rw [show (withPages m).write64 w.1 w.2 = withPages (m.write64 w.1 w.2) from store_through ..]
    exact ih _

/-- Both actual source-machine first returns have identical final bytes everywhere,
even at addresses whose permissions the page-granular loader changes. -/
theorem first_returns (s : State) (h : ValidEntry s) :
    ∃ before after, Post AslClosure.tick s before ∧ Post AslClosure.tick (enter s) after ∧
      after.mem = withPages before.mem ∧ Reference.readback after = reference ∧
      Reference.readback before = reference := by
  have agree : LiveAgreement AslClosure.tick := AslClosure.tick_eq ▸ LanguageReference.step_agrees
  obtain ⟨before,hb,rb⟩ := transfer agree s h
  obtain ⟨after,ha,ra⟩ := transfer agree (enter s) (entry_valid s h)
  refine ⟨before,after,hb,ha,?_,ra,rb⟩
  rw [hb.memory,ha.memory]
  exact stores_through ..

end AslClosure.Ports.Pages
