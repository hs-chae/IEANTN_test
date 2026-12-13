import LCMClosure.Endpoint
import LCMClosure.NativeStore
import ISAConsumer.Audit

namespace LCMClosure.NativeStore
open Arm64 BinaryLCM

/-- Fresh-to-reference transfer for all admitted callers; each actual site-34
    write installs the memory supplied by the native typed HOL relation. -/
theorem caller (p : CpuProgram Unit Unit) (a : Reference.State) (valid : Reference.ValidEntry a) :
    Buffer tick a := buffer_from_flow tick (follow_edges tick (edge p)) a valid

theorem executed_cover (p : CpuProgram Unit Unit) (a : Reference.State) (valid : Reference.ValidEntry a) :
    Certified tick a := certify_buffer tick a (caller p a valid)

theorem historical (p : CpuProgram Unit Unit) (hd : Dusart2018.v1.proposition_5_4)
    (n : ℕ) (hn : 10712529 ≤ n) : ISAConsumer.HistoricalBound n :=
  quantitative_from_result tick (executed_cover p _ LanguageReference.initialEntry) hd n hn

end LCMClosure.NativeStore

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let roots := [`LCMClosure.NativeStore.edge,`LCMClosure.NativeStore.caller,
    `LCMClosure.NativeStore.executed_cover,`LCMClosure.NativeStore.historical]
  for root in roots do
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axiom at {root}: {axioms}"
    let decl ← getConstInfo root
    logInfo m!"CHECKED {root}: {decl.type}\nAXIOMS {axioms}"
  ISAConsumer.Audit.requirePaths `LCMClosure.NativeStore.historical
    [`LCMClosure.NativeStore.executed_cover,`LCMClosure.NativeStore.returned_arch,
     `LCMClosure.NativeStore.result_native,`HOLBridge.SiteMemory.raw_outcomes,
     `HOLBridge.SiteMemory.graph_iff,`LCMClosure.reference_edge,`LCMClosure.Store.raw_project_iff,
     `BinaryLCM.covered_of_returned,`BinaryLCM.quantitative_of_finite]
    [`LCMClosure.quantitative,`LCMSourcePV.prime_cover_checked]
