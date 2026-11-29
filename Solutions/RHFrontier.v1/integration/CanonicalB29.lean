/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Nodes.FinitePsiThetaKernel.v1.Conclusions
import B29Theta
import Lean

namespace RHFrontier.NetworkKernelTheta
open Real PNT.FinitePsiTheta

theorem punctured_08 : FinitePsiThetaKernel.v1.punctured_08 := by
  exact PNT.B29Theta.punctured_band

theorem cube_child_08 (finite : FinitePsiThetaKernel.v1.punctured_08) :
    FinitePsiThetaKernel.v1.cube_child_08 := by
  exact Punctured.punctured_to_cube finite

theorem power_correction (cube : FinitePsiThetaKernel.v1.cube_child_08)
    (band : ButheNumerics.v1.eq_6_2) (main : Buthe.v1.theorem_2_psi) :
    FinitePsiThetaKernel.v1.power_correction := by
  intro x hx hX
  exact Punctured.correction cube band main hx hX

theorem exact_gain : FinitePsiThetaKernel.v1.exact_gain := by
  intro x hx
  exact PNT.B29Theta.exact_published_gain hx

theorem theta_deviation (mass : FinitePsiThetaKernel.v1.power_correction)
    (main : Buthe.v1.theorem_2_psi) : FinitePsiThetaKernel.v1.theta_deviation := by
  intro x hx hX
  have hp := mass x hx hX
  have hm := (abs_le.mp (main x (by norm_num at hx; linarith only [hx])
    (by norm_num at hX ⊢; linarith only [hX]))).1
  change FinitePsiThetaFrontier.v1.mass (4 / 5) x - (94 / 100 : ℝ) * sqrt x ≤
    x - Chebyshev.theta x
  linarith only [hp, hm]

theorem theta_strict (bound : FinitePsiThetaKernel.v1.theta_deviation)
    (gain : FinitePsiThetaKernel.v1.exact_gain) : FinitePsiThetaKernel.v1.theta_strict := by
  intro x hx hX
  have hb := bound x hx hX
  have hg := gain x (le_trans (by norm_num) hx)
  have hr : 0 < FinitePsiThetaFrontier.v1.root x 6 :=
    rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) hx) _
  constructor
  · unfold FinitePsiThetaFrontier.v1.deviation
    linarith only [hg, hr]
  · exact hb

theorem table20_theta (mass : FinitePsiThetaKernel.v1.power_correction)
    (table : Buthe.v1.table_1_interval_bounds) : FinitePsiThetaKernel.v1.table20_theta := by
  intro x hx hX
  have hp := mass x (by norm_num at hx ⊢; linarith only [hx])
    (by norm_num at hX ⊢; linarith only [hX])
  have member : ((20000000000 : ℝ), (-(75 / 100) : ℝ), (64 / 100 : ℝ)) ∈
      Buthe.v1.table_1 := by norm_num [Buthe.v1.table_1]
  have hm := (table _ member x hx (by norm_num; exact hX)).1
  have divided := (le_div_iff₀ (sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) hx))).mp hm
  linarith only [hp, divided]



#print axioms punctured_08

#print axioms cube_child_08

#print axioms power_correction

#print axioms exact_gain

#print axioms theta_deviation

#print axioms theta_strict

#print axioms table20_theta

open Lean in
private partial def leadingUses : Expr → List (String × Bool)
  | .lam name _ body _ => (name.toString, body.hasLooseBVar 0) :: leadingUses body
  | .mdata _ body => leadingUses body
  | _ => []

open Lean in
run_cmd do
  let env ← getEnv
  let roots := #[``RHFrontier.NetworkKernelTheta.punctured_08,
    ``RHFrontier.NetworkKernelTheta.cube_child_08,
    ``RHFrontier.NetworkKernelTheta.power_correction,
    ``RHFrontier.NetworkKernelTheta.exact_gain,
    ``RHFrontier.NetworkKernelTheta.theta_deviation,
    ``RHFrontier.NetworkKernelTheta.theta_strict,
    ``RHFrontier.NetworkKernelTheta.table20_theta]
  for root in roots do
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
      throwError m!"Unexpected canonical kernel theta axiom {root}: {axioms}"
  let some (.thmInfo leaf) := env.find? ``RHFrontier.NetworkKernelTheta.punctured_08
    | throwError "Missing kernel-only numerical leaf"
  unless leaf.value.getUsedConstants.contains ``RHFrontier.PNT.B29Theta.punctured_band do
    throwError "Actual kernel numerical provider not consumed"
  let expected := #[(``RHFrontier.NetworkKernelTheta.cube_child_08, "finite"),
    (``RHFrontier.NetworkKernelTheta.power_correction, "cube"), (``RHFrontier.NetworkKernelTheta.power_correction, "band"),
    (``RHFrontier.NetworkKernelTheta.power_correction, "main"), (``RHFrontier.NetworkKernelTheta.theta_deviation, "mass"),
    (``RHFrontier.NetworkKernelTheta.theta_deviation, "main"), (``RHFrontier.NetworkKernelTheta.theta_strict, "bound"),
    (``RHFrontier.NetworkKernelTheta.theta_strict, "gain"), (``RHFrontier.NetworkKernelTheta.table20_theta, "mass"),
    (``RHFrontier.NetworkKernelTheta.table20_theta, "table")]
  for (root, required) in expected do
    let some (.thmInfo info) := env.find? root | throwError m!"Missing canonical kernel consumer {root}"
    unless (leadingUses info.value).any (fun item => item.1==required && item.2) do
      throwError m!"Unused canonical kernel input {root}: {required}"
  logInfo "CANONICAL_B29_THETA_AUDIT_PASS roots=7 inputs=10 numerical-leaf-used kernel-only no-native no-PV-claim"

end RHFrontier.NetworkKernelTheta
