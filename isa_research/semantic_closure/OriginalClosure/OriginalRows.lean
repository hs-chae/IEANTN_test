import Mathlib.Basic.ExistsUnique
import HintSimulation
import RegisterBranches
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace OriginalClosure.RegisterComplement
open HOLBridge.DeepMind

def outside (w : BitVec 32) : Prop :=
  w &&& 0xff9ffc1f#32 = 0xd61f0000#32 ∧ w &&& 0xfffffc1f#32 ≠ 0xd65f0000#32

/-- Exactly three opcode fields are outside the native RET pattern. Two are
    executable register jumps in DeepMind; the fourth encoding is reserved. -/
theorem complete (w : BitVec 32) :
    outside w ↔ ∃! p : BitVec 2 × BitVec 5, w = regBranchWord p.1 p.2 ∧ p.1 ≠ 2 := by
  have fields : ∀ (a : BitVec 2) (r : BitVec 5),
      ((regBranchWord a r).extractLsb' 21 2,(regBranchWord a r).extractLsb' 5 5) = (a,r) ∧
      ((regBranchWord a r) &&& 0xfffffc1f#32 = 0xd65f0000#32 ↔ a = 2) := by decide +kernel
  constructor
  · rintro ⟨mask,exclude⟩
    let p := (w.extractLsb' 21 2,w.extractLsb' 5 5)
    have raw := (regBranchWord_all w).mp mask
    refine ⟨p,⟨raw,fun h => exclude (raw ▸ (fields _ _).2.mpr h)⟩,?_⟩
    rintro ⟨a,r⟩ ⟨eq,_⟩
    exact ((congrArg (fun z : BitVec 32 => (z.extractLsb' 21 2,z.extractLsb' 5 5)) eq).trans (fields a r).1).symm
  · rintro ⟨⟨a,r⟩,⟨rfl,no⟩,_⟩
    exact ⟨regBranchWord_mask a r,fun h => no ((fields a r).2.mp h)⟩

end OriginalClosure.RegisterComplement

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let roots := [`HOLBridge.StatePorts.positive_outcomes,`HOLBridge.StatePorts.positive_events,
    `HOLBridge.StatePorts.executable_coverage,`HOLBridge.StatePorts.dmHintTotal,`HOLBridge.StatePorts.laneBytes,
    `OriginalClosure.RegisterComplement.complete,`HOLBridge.DeepMind.regBranchDecode,
    `HOLBridge.DeepMind.regBranchStep,`HOLBridge.DeepMind.regBranchTrace]
  for root in roots do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "unexpected axioms {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"
