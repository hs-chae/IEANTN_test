/-
Copyright (c) 2026 the IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Transfer.Fetch
import ISAIndependent.Application.Additional

namespace FreshTransfer
open FreshA64

def onlyCode (a : Word) : Bool := decide (0x400000 ≤ a.toNat ∧ a.toNat < 0x4000a4)
def onlyOutput (a : Word) : Bool := decide (0x420008 ≤ a.toNat ∧ a.toNat < 0x421008)
abbrev tight : FlatMap := Application.exampleMap
theorem tight_OK : Application.MappingOK tight := Application.exampleMap_ok

theorem allowed_first (f : Word → Bool) (a : Word) (n : Nat)
    (ok : permitted f a (n+1) = true) : f a = true := by
  simp only [permitted, Bool.and_eq_true] at ok
  have h := ok.2
  exact (by simpa using (List.all_eq_true.mp h 0 (by simp)))

theorem active_pc {a : Word} (align : a.toNat % 4 = 0)
    (fe : permitted tight.executable a 4 = true) :
    ∃ j : Fin 41, a = FreshA64.producerBase + (4*j.val).toUInt64 := by
  have hr := allowed_first onlyCode a 3 fe
  simp [onlyCode] at hr
  let j := (a.toNat - 0x400000)/4
  have hj : j < 41 := by dsimp [j]; omega
  refine ⟨⟨j,hj⟩, UInt64.toNat_inj.mp ?_⟩
  have h : ∀ i : Fin 41, (FreshA64.producerBase + (4*i.val).toUInt64).toNat =
      0x400000 + 4*i.val := by decide +kernel
  rw [h ⟨j,hj⟩]
  dsimp [j]
  omega

theorem active_slot {a v : Word} (ok : storePermitted tight (some (a,v)) = true) :
    ∃ k : Fin 512, a = Application.slot k.val := by
  change ((false || (a.toNat % 8 == 0)) && permitted onlyOutput a 8) = true at ok
  simp at ok
  have hr := allowed_first onlyOutput a 7 ok.2
  simp [onlyOutput] at hr
  let j := (a.toNat - 0x420008)/8
  have hj : j < 512 := by dsimp [j]; omega
  refine ⟨⟨j,hj⟩, UInt64.toNat_inj.mp ?_⟩
  rw [Application.slot_nat hj]
  dsimp [j]
  omega

theorem words_match : ∀ j : Fin 41, Application.words[j.val]! = raw j := by decide +kernel

structure SiteEdge (s t : State) (i : Fin 41) : Prop where
  pc : s.pc = producerBase + (4*i.val).toUInt64
  image : fetch s.mem s.pc = raw i
  store : i.val = 34 → ∃ k : Fin 512, s.regs 4 + (s.regs 0 <<< 3) = Application.slot k.val
  exec : FreshA64.exec (freshInstr i.val) s = t
  loaded : Application.CodeLoaded t.mem

theorem checked_edge (s t : State) (code : Application.CodeLoaded s.mem)
    (edge : stepIn tight s = some t) : ∃ j, SiteEdge s t j := by
  have ha : s.pc.toNat % 4 = 0 := by
    by_cases h : s.pc.toNat % 4 = 0
    · exact h
    · simp [stepIn, h] at edge
  have hx : permitted tight.executable s.pc 4 = true := by
    cases h : permitted tight.executable s.pc 4
    · simp [stepIn, ha, h] at edge
    · rfl
  obtain ⟨j,hp⟩ := active_pc ha hx
  have im : fetch s.mem s.pc = raw j := hp ▸ (code j).trans (words_match j)
  have di : FreshA64.decode (fetch s.mem s.pc) = some (freshInstr j.val) :=
    im ▸ (decodes j).2.1
  let e := eval (freshInstr j.val) s.pc s.regs s.sp s.flags
  change stepIn tight s = some t at edge
  simp only [stepIn, ha, hx, Bool.not_true, bne_self_eq_false, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, di] at edge
  change (if storePermitted tight e.store then some (applyEffect e s) else none) = some t at edge
  have ok : storePermitted tight e.store = true := by
    cases h : storePermitted tight e.store <;> simp_all
  simp [ok] at edge
  refine ⟨j, hp, im, ?_, edge, ?_⟩
  · intro hj
    have he : e.store = some (s.regs 4 + (s.regs 0 <<< 3), s.regs 11) := by
      simp [e, hj, freshInstr, eval, getX, getBase]
    exact active_slot (he ▸ ok)
  · rw [← edge]
    change Application.CodeLoaded (match e.store with
      | none => s.mem | some (a,v) => write64 s.mem a v)
    cases h : e.store with
    | none => exact code
    | some event =>
      rcases event with ⟨a,v⟩
      obtain ⟨k,hk⟩ := active_slot (h ▸ ok)
      rw [hk]
      exact Application.codeStore s.mem code k.val k.isLt v

end FreshTransfer
