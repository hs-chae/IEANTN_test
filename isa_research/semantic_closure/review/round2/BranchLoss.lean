import Branches
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace RoundTwo
open Arm64 HOLBridge.DeepMind

/-- Running Linux states with the little-endian bytes for B #0 and B #4,
at exactly the same fetch PC and with all permissions identical. -/
def entry (forward : Bool) : State :=
  let byte (a : BitVec 64) : BitVec 8 :=
    if a = 3 then 0x14 else if a = 0 ∧ forward then 1 else 0
  {(default : State) with pc := 0, status := .Running, mem := Mem.ofFn byte (fun _ => some Perm.rx)}

def imm (forward : Bool) : BitVec 26 := if forward then 1 else 0

def after (forward : Bool) : State :=
  (entry forward).setPC ((entry forward).pc + branchOffset (imm forward))

private theorem image (f : Bool) :
    (entry f).mem.read32 (entry f).pc = branchWord false (imm f) := by
  cases f <;> decide +kernel

private theorem aligned (f : Bool) : (entry f).pc.toNat % 4 = 0 := rfl
private theorem grant (f : Bool) : (entry f).mem.canExec (entry f).pc 4 = true := by
  cases f <;> decide +kernel

theorem runs (p : Program) (f : Bool) :
    Step p (entry f) (after f) ∧ stepEffects p (entry f) (after f) = [.pc 0] := by
  constructor
  · exact (branchStep p _ _ false (imm f) rfl (aligned f) (grant f) (image f)).2 rfl
  · exact branchTrace p _ _ false (imm f) (aligned f) (grant f) (image f)

/-- Even the branch target coordinate of the native HOL jump cannot be
recovered from just the DeepMind effects. Both actual executions exist.
A translator allowed to inspect the raw word or states has a different type. -/
theorem cannotRecoverTarget (p : Program) :
    ¬∃ translate : List Effect → BitVec 64,
      ∀ f : Bool, Step p (entry f) (after f) →
        translate (stepEffects p (entry f) (after f)) = (after f).pc := by
  rintro ⟨T,h⟩
  obtain ⟨s0,e0⟩ := runs p false
  obtain ⟨s4,e4⟩ := runs p true
  have x := h false s0
  have y := h true s4
  rw [e0] at x
  rw [e4] at y
  have c := x.symm.trans y
  exact (by decide +kernel : (after false).pc ≠ (after true).pc) c

def rawEntry (w : BitVec 32) : State :=
  let b (a : BitVec 64) := if a = 0 then w.extractLsb' 0 8 else
    if a = 1 then w.extractLsb' 8 8 else if a = 2 then w.extractLsb' 16 8 else w.extractLsb' 24 8
  {(default : State) with pc := 0, status := .Running, mem := Mem.ofFn b (fun _ => some Perm.rx)}

private theorem loaded (w : BitVec 32) : (rawEntry w).mem.read32 (rawEntry w).pc = w := by
  change ((w.extractLsb' 24 8 ++ w.extractLsb' 16 8) ++ w.extractLsb' 8 8) ++ w.extractLsb' 0 8 = w
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact @BitVec.extractLsb'_append_extractLsb' 24 8 w

/-- All 2^26 B immediate encodings have this same complete trace at PC zero,
and each has its own successor target. No reasoning by sampled execution. -/
theorem allOffsets (p : Program) :
    (∀ u : BitVec 26, ∃ s t : State, Step p s t ∧ stepEffects p s t = [.pc 0] ∧
      s.pc = 0 ∧ s.mem.read32 s.pc = branchWord false u ∧ t.pc = branchOffset u) ∧
    (∀ u v : BitVec 26, branchOffset u = branchOffset v → u = v) := by
  constructor
  · intro u
    let s := rawEntry (branchWord false u)
    let t := s.setPC (s.pc + branchOffset u)
    have pc : s.pc = 0 := rfl
    have exec : s.mem.canExec s.pc 4 = true := rfl
    refine ⟨s,t,(branchStep p s t false u rfl rfl exec (loaded _)).2 rfl,
      branchTrace p s t false u rfl exec (loaded _), pc, loaded _, ?_⟩
    exact BitVec.zero_add _
  · intro u v eq
    apply BitVec.eq_of_toNat_eq
    have same := congrArg BitVec.toInt eq
    rw [branchOffset_signed,branchOffset_signed] at same
    have ub := u.isLt
    have vb := v.isLt
    change u.toNat < 67108864 at ub
    change v.toNat < 67108864 at vb
    split at same <;> split at same <;> omega

open Lean Elab Command
run_cmd liftTermElabM do
  for root in [`RoundTwo.runs, `RoundTwo.cannotRecoverTarget, `RoundTwo.allOffsets] do
    let ax ← collectAxioms root
    unless ax.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axiom: {ax}"
    logInfo m!"{root}: {(← getConstInfo root).type}\nAXIOMS {ax}"

end RoundTwo
