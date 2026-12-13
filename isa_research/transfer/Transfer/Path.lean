/-
Copyright (c) 2026 the IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Transfer.Exec
import Transfer.Fetch

namespace FreshTransfer
open Arm64

def site (i : Fin 41) : UInt64 := FreshA64.producerBase + (4*i.val).toUInt64
def slot (k : Fin 512) : UInt64 := 0x420008 + (8*k.val).toUInt64

theorem aligned : ∀ i, (site i).toNat % 4 = 0 := by decide +kernel

structure Grants {V : Type} (m : Mem V) : Prop where
  code : ∀ i, m.canExec (site i).toBitVec 4 = true
  output : ∀ k, m.canWrite (slot k).toBitVec 8 = true

theorem Grants.transport {V : Type} {m m' : Mem V} (g : Grants m)
    (e : m'.perm = m.perm) : Grants m' := by
  constructor
  · intro i
    exact (allPerm_congr m' m e _ _ _).trans (g.code i)
  · intro k
    exact (allPerm_congr m' m e _ _ _).trans (g.output k)

/-- Witnesses carry the actual fetched raw word, first-stop guard, and the sole store's slot.
    No upstream machine state, transition or result appears in these fresh-side premises. -/
inductive SitePath (halt : UInt64) : FreshA64.State → FreshA64.State → Prop
  | done (s : FreshA64.State) (hit : s.pc = halt) : SitePath halt s s
  | next (j : Fin 41) {s f : FreshA64.State}
      (live : s.pc ≠ halt) (pc : s.pc = site j) (image : FreshA64.fetch s.mem s.pc = raw j)
      (store : j.val = 34 → ∃ k : Fin 512, s.regs 4 + (s.regs 0 <<< (3 : UInt64)) = slot k)
      (tail : SitePath halt (FreshA64.exec (freshInstr j.val) s) f) : SitePath halt s f

private theorem unique_step {O V : Type} [VmMeta V] {p : CpuProgram O V}
    {s t : CpuState O V} {i : Instr} (h : p.fetchMem s.mem s.pc = some i)
    (n : i ≠ .system false 0#16) (edge : Step p s t) : t = execInstPure i s := by
  cases edge with
  | exec _ hf _ => rw [h] at hf; cases hf; rfl
  | exec_svc _ hf _ => rw [h] at hf; exact (n (Option.some.inj hf)).elim
  | halt_unmapped _ hf => rw [h] at hf; contradiction

/-- Every original machine execution from a related running state reaches the same projected
    result. The existential StepsUntil path also certifies the first return. -/
theorem transport_with {O V : Type} [VmMeta V] (p : CpuProgram O V)
    (corr : ∀ (j : Fin 41) (d : CpuState O V), StoreOK j.val d →
      let t := execInstPure (dmInstr j.val) d
      project t = FreshA64.exec (freshInstr j.val) (project d) ∧
      extra t = extra d ∧ t.mem.perm = d.mem.perm)
    (halt : UInt64)
    {s f : FreshA64.State} (path : SitePath halt s f) (d : CpuState O V)
    (rel : project d = s) (run : d.status = .Running) (g : Grants d.mem) :
    (∃ t, StepsUntil p (fun x => x.pc = halt.toBitVec) d t ∧
      t.pc = halt.toBitVec ∧ project t = f ∧ extra t = extra d ∧ t.mem.perm = d.mem.perm) ∧
    StepReaches p (fun t => t.pc = halt.toBitVec ∧ project t = f ∧
      extra t = extra d ∧ t.mem.perm = d.mem.perm) d := by
  induction path generalizing d with
  | done s hit =>
    have hp : d.pc = halt.toBitVec := congrArg UInt64.toBitVec ((congrArg FreshA64.State.pc rel).trans hit)
    exact ⟨⟨d, .refl _, hp, rel, rfl, rfl⟩, .here ⟨hp,rel,rfl,rfl⟩⟩
  | next j live pc image store tail ih =>
    subst_vars
    have hp : d.pc = (site j).toBitVec := congrArg UInt64.toBitVec pc
    have ha : d.pc.toNat % 4 = 0 := hp ▸ aligned j
    have hg : d.mem.canExec d.pc 4 = true := hp ▸ g.code j
    have hf := fetch_for_site p d j ha hg image
    have hv : StoreOK j.val d := by
      intro hj
      obtain ⟨k, he⟩ := store hj
      have eq := congrArg UInt64.toBitVec he
      change d.regs.read 4 + (d.regs.read 0 <<< 3) = (slot k).toBitVec at eq
      rw [eq]
      exact g.output k
    obtain ⟨he, haux, hperm⟩ := corr j d hv
    let next := execInstPure (dmInstr j.val) d
    have edge : Step p d next := .exec run hf (decodes j).2.2
    have hn : next.status = .Running := (congrArg Prod.fst haux).trans run
    obtain ⟨⟨t, pt, ht, hr, haux', hperm'⟩, all⟩ := ih next he hn (g.transport hperm)
    have notHit : d.pc ≠ halt.toBitVec := fun h => live (congrArg UInt64.ofBitVec h)
    refine ⟨⟨t, .step notHit edge pt, ht, hr, haux'.trans haux, hperm'.trans hperm⟩, ?_⟩
    have eAux : extra next = extra d := haux
    have ePerm : next.mem.perm = d.mem.perm := hperm
    rw [eAux, ePerm] at all
    exact .step run ⟨next,edge⟩ (fun t e => (unique_step hf (decodes j).2.2 e) ▸ all)

end FreshTransfer
