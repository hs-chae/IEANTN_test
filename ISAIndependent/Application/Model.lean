import ISAIndependent.Checked
import ISAIndependent.Application.Fixture
import ISAIndependent.Application.Region

namespace FreshA64.Application

abbrev base : Word := 0x400000
abbrev stop : Word := 0x410020

structure Regs where
  count : Word
  low : Word
  scale : Word
  minusOne : Word
  candidate : Word
  divisor : Word
  scratch : Word
  deriving Inhabited, DecidableEq, Repr

def Regs.file (r : Regs) (orig : RegFile) : RegFile := fun k =>
  if k == 0 then r.count else if k == 8 then r.low else if k == 9 then r.scale else
  if k == 10 then r.minusOne else if k == 11 then r.candidate else
  if k == 12 then r.divisor else if k == 13 then r.scratch else
  if k == 1 then 89693 else if k == 2 then 125 else if k == 3 then 512 else
  if k == 4 then 0x420008 else if k == 30 then stop else orig k

def view (orig : State) (pc : Word) (r : Regs) (f : Flags) (m : ByteMem) : State :=
  { orig with pc := pc, regs := r.file orig.regs, flags := f, mem := m }

def CodeLoaded (m : ByteMem) : Prop :=
  ∀ j : Fin 41, fetch m (base + (4*j.val).toUInt64) = words[j.val]!

def Entry (s : State) : Prop :=
  s.pc = base ∧ CodeLoaded s.mem ∧ s.regs 0 = 3273 ∧ s.regs 1 = 89693 ∧
  s.regs 2 = 125 ∧ s.regs 3 = 512 ∧ s.regs 4 = 0x420008 ∧ s.regs 30 = stop

def initialRegs (s : State) : Regs :=
  ⟨3273, s.regs 8, s.regs 9, s.regs 10, s.regs 11, s.regs 12, s.regs 13⟩

theorem initial_view (s : State) (h : Entry s) :
    view s base (initialRegs s) s.flags s.mem = s := by
  obtain ⟨hp, _, h0, h1, h2, h3, h4, h30⟩ := h
  have hr : (initialRegs s).file s.regs = s.regs := by
    funext k
    by_cases h0k : k = 0
    · subst k; exact h0.symm
    by_cases h8k : k = 8
    · subst k; rfl
    by_cases h9k : k = 9
    · subst k; rfl
    by_cases h10k : k = 10
    · subst k; rfl
    by_cases h11k : k = 11
    · subst k; rfl
    by_cases h12k : k = 12
    · subst k; rfl
    by_cases h13k : k = 13
    · subst k; rfl
    by_cases h1k : k = 1
    · subst k; exact h1.symm
    by_cases h2k : k = 2
    · subst k; exact h2.symm
    by_cases h3k : k = 3
    · subst k; exact h3.symm
    by_cases h4k : k = 4
    · subst k; exact h4.symm
    by_cases h30k : k = 30
    · subst k; exact h30.symm
    simp [Regs.file, h0k, h8k, h9k, h10k, h11k, h12k, h13k, h1k, h2k, h3k, h4k, h30k]
  unfold view
  rw [hr, ← hp]

structure MappingOK (mapping : FlatMap) : Prop where
  fetch : ∀ i : Fin 41, permitted mapping.executable (base + (4*i.val).toUInt64) 4 = true
  store : ∀ j, j < 512 → ∀ v, storePermitted mapping (some (slot j, v)) = true
  read : ∀ j, j < 512 → permitted mapping.readable (slot j) 8 = true

/-- Every source is checked against the return address before fetching. -/
inductive Path : State → State → Prop
  | refl (s) : Path s s
  | cons {s t u} (live : s.pc ≠ stop) (next : step s = some t)
      (checked : ∀ mapping, MappingOK mapping → stepIn mapping s = some t)
      (tail : Path t u) : Path s u

theorem Path.single {s t} (h : s.pc ≠ stop) (hs : step s = some t)
    (checked : ∀ mapping, MappingOK mapping → stepIn mapping s = some t) : Path s t :=
  .cons h hs checked (.refl t)

theorem Path.trans {s t u} (h : Path s t) (g : Path t u) : Path s u := by
  induction h with
  | refl => exact g
  | cons live next checked _ ih => exact .cons live next checked (ih g)

theorem Path.terminates {s t} (h : Path s t) (ht : t.pc = stop) :
    ∃ fuel, runTo stop fuel s = some t := by
  induction h with
  | refl => exact ⟨0, by simp [runTo, ht]⟩
  | cons live next _ _ ih =>
    obtain ⟨fuel, h⟩ := ih ht
    exact ⟨fuel+1, by simp [runTo, live, next, h]⟩

theorem Path.terminatesIn {s t} (h : Path s t) (ht : t.pc = stop) (mapping : FlatMap)
    (ok : MappingOK mapping) : ∃ fuel, runToIn mapping stop fuel s = some t := by
  induction h with
  | refl => exact ⟨0, by simp [runToIn, ht]⟩
  | cons live _ checked _ ih =>
    obtain ⟨fuel, h⟩ := ih ht
    exact ⟨fuel+1, by simp [runToIn, live, checked mapping ok, h]⟩

end FreshA64.Application
