/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import Better
import Lean

/-! Exact kernel-only finite numerical output. No source-first program
verification is claimed for this Lean finite computation. -/
namespace RHFrontier.B29.Kernel
open Real

theorem psi_0803235 {x : ℝ} (hx : 17 ≤ x) (hX : x < 16384) :
    |Chebyshev.psi x - x| ≤ (803235 / 1000000 : ℝ) * sqrt x :=
  PsiFast.improved x hx hX

theorem psi_08_off_critical {x : ℝ} (hx : 17 ≤ x) (hX : x < 16384)
    (safe : ⌊x⌋₊ ≠ 1422) : |Chebyshev.psi x - x| ≤ (4 / 5 : ℝ) * sqrt x :=
  PsiFast.outside_critical x hx hX safe

#print axioms psi_0803235
#print axioms psi_08_off_critical

open Lean in
run_cmd do
  let env ← getEnv
  let pairs := #[(``RHFrontier.B29.Kernel.psi_0803235, ``PsiFast.improved),
    (``RHFrontier.B29.Kernel.psi_08_off_critical, ``PsiFast.outside_critical)]
  for (root, actual) in pairs do
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
      throwError m!"B29 kernel facade unexpected axiom {root}: {axioms}"
    let some (.thmInfo info) := env.find? root | throwError m!"Missing kernel facade {root}"
    unless info.value.getUsedConstants.contains actual do
      throwError m!"B29 kernel numerical output unused {root}"
  logInfo "B29_KERNEL_FACADE_AUDIT_PASS roots=2 actual-numerical-output-consumed no-native no-PV-claim"

end RHFrontier.B29.Kernel
