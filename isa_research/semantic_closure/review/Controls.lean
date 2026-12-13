import LCMClosure.DecodeStore
import LCMClosure.Endpoint
import SemanticFP.NuSteps
import Logic
import ISAConsumer.Audit

namespace SemanticReview
open Arm64 LCMClosure.Store

/-- The original width, extension, scale, Rm and Rt match. Changing Rn alone
from X30 to SP changes whether the *independent raw decoder* supports the word. -/
theorem baseRegisterControl :
    word 30 0 0 0 = 0xf8206bc0#32 ∧ word 31 0 0 0 = 0xf8206be0#32 ∧
    FreshA64.decode (UInt32.ofBitVec (word 30 0 0 0)) = some (.strReg 0 30 0 false) ∧
    FreshA64.decode (UInt32.ofBitVec (word 31 0 0 0)) = none ∧
    decode (word 31 0 0 0) = some (instruction 31 0 0 false) := by
  decide +kernel

/-- Even PC alone distinguishes the rejected-grant case on a supported word. -/
theorem deniedWriteControl (s : CpuState O V) [VmMeta V]
    (denied : s.mem.canWrite (address s 30 0 false) 8 = false) :
    (FreshTransfer.project (execInstPure (instruction 30 0 0 false) s)).pc ≠
    (FreshA64.exec (.strReg 0 30 0 false) (FreshTransfer.project s)).pc := by
  rw [native]
  simp only [↓reduceIte, denied, Bool.false_eq_true]
  change UInt64.ofBitVec s.pc ≠ UInt64.ofBitVec s.pc + 4
  intro h
  have eq := congrArg UInt64.toBitVec h
  change s.pc = s.pc + 4#64 at eq
  have diff := congrArg (· - s.pc) eq
  rw [BitVec.sub_self, BitVec.add_comm s.pc 4#64, BitVec.add_sub_cancel] at diff
  contradiction

/-- Matching permission bits alone do not match grant behavior. An eight-byte
access at the final four bytes wraps on the original model; the independent
flat EL0 map imposes a 48-bit physical interval end. -/
theorem wrappedGrantControl :
    FreshA64.permitted (fun _ => true) 0xfffffffffffffffc 8 = false ∧
    (Mem.ofFn (V := Unit) (fun _ => 0) (fun _ => some Perm.rw)).canWrite
      0xfffffffffffffffc#64 8 = true := by decide +kernel

/-- A valid independent caller can have arbitrary values at nonarchitectural
Nat register indices. Literal equality to a projected original state therefore
cannot be a two-way covering state relation, even on valid callers. -/
theorem callerCoverageControl :
    ∃ s : FreshA64.State, FreshA64.Application.Entry s ∧
      ∀ d : BinaryLCM.Cpu, FreshTransfer.project d ≠ s := by
  let c := FreshA64.Application.canonicalEntry
  let s := {c with regs := fun i => if i = 32 then 1 else c.regs i}
  refine ⟨s, ?_, ?_⟩
  · have valid : FreshA64.Application.Entry c := FreshA64.Application.canonicalEntry_ok
    simpa only [s, FreshA64.Application.Entry, Nat.reduceEqDiff, ↓reduceIte] using valid
  · intro d h
    have eq := congrArg (fun t : FreshA64.State => t.regs 32) h
    change (0 : UInt64) = 1 at eq
    contradiction

/-- A partial FP reference can agree on every successful step while returning
no result even on an exact, valid binary64 operation (least subnormal times one). -/
theorem subnormalControl :
    SemanticFP.Arm.binary64 .mul 1 0x3ff0000000000000 = none := by decide +kernel

/-- Ties at an even and an odd floor identify ties-to-even. -/
theorem roundControl : SemanticFP.Arm.roundMantissa (5/2) = 2 ∧
    SemanticFP.Arm.roundMantissa (7/2) = 4 := by decide +kernel

private theorem ignoreProof {P : Prop} (_ : P) : True := True.intro

/-- A deliberately irrelevant argument still creates a proof-value path. The
actual application's use of its returned buffer requires manual inspection. -/
theorem deadPathControl : True := ignoreProof baseRegisterControl

open Lean Elab Command
run_cmd liftTermElabM do
  let standard := #[`propext, `Classical.choice, `Quot.sound]
  for root in [`LCMClosure.Store.native_decode, `LCMClosure.Store.native_raw] do
    let extra := (← Lean.collectAxioms root).filter (!standard.contains ·)
    unless extra.size == 36 && extra.all
        (fun n => "LCMClosure.Store.native_decode._native.bv_decide.ax_".isPrefixOf n.toString) do
      throwError "unexpected axiom profile at reviewed revision for {root}: {extra}"
    logInfo m!"PUSHED {root} depends on {extra.size} native bv_decide axioms"
  for root in [`SemanticReview.baseRegisterControl, `SemanticReview.deniedWriteControl,
               `SemanticReview.wrappedGrantControl, `SemanticReview.callerCoverageControl,
               `SemanticReview.subnormalControl, `SemanticReview.roundControl] do
    let axioms ← Lean.collectAxioms root
    unless axioms.all (standard.contains ·) do
      throwError "unexpected axioms for {root}: {axioms}"
    logInfo m!"CONTROL {root} checked; axioms {axioms}"
  ISAConsumer.Audit.requirePaths `SemanticReview.deadPathControl
    [`SemanticReview.baseRegisterControl] []
  ISAConsumer.Audit.requirePaths `LCMClosure.quantitative
    [`LCMClosure.certified_execution, `AslClosure.DDI.rule_binding, `AslClosure.tick_eq,
     `FreshTransfer.agree_at, `FreshA64.Application.machine_returns,
     `BinaryLCM.covered_of_returned, `BinaryLCM.quantitative_of_finite]
    [`LCMClosure.Store.native_raw, `LCMClosure.Store.native, `LCMClosure.Store.allowed,
     `SemanticFP.Nu.strictNu, `HOLBridge.Logic.cell_iff, `BinaryLCM.realized_cover]

end SemanticReview
