/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FinitePsiThetaChildren
import FinitePsiSourceFinal
import IEANTN.Nodes.Buthe.v1.Conclusions
import IEANTN.Nodes.ButheNumerics.v1.Conclusions
import Lean

/-! Actual source-first finite output is consumed in an improved prime-power
correction for θ. The published .81 child input is restricted to100..5e10.
The main-x bound is either the full .94 ψ input or an actual signed Table1 row.
No all-real1.95 theta premise, RH, QRH, or new numerical premise is introduced. -/
namespace RHFrontier.PNT.FinitePsiTheta.Source
open Real

theorem published_band_same : PublishedPsiBand = ButheNumerics.v1.eq_6_2 := by
  norm_num [PublishedPsiBand, ButheNumerics.v1.eq_6_2]

theorem source_finite : FinitePsiBound := by
  intro t ht hT
  exact RHFrontier.FinitePsiEndpointPV.source_first_psi_08033 ht hT

theorem root_sqrt_three {x : ℝ} (hx : 0 ≤ x) :
    sqrt (root x 3) = root x 6 := by
  unfold root
  rw [sqrt_eq_rpow, ← rpow_mul hx]
  congr 1
  norm_num

theorem actual_source_mass (band : ButheNumerics.v1.eq_6_2)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    massLower (8033 / 10000) x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  have h : PublishedPsiBand := by rw [published_band_same]; exact band
  exact actual_mass_lower h source_finite hx hX

theorem actual_source_theta (band : ButheNumerics.v1.eq_6_2)
    (main : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    deviationLower (81 / 100) x < deviationLower (8033 / 10000) x ∧
      deviationLower (8033 / 10000) x ≤ x - Chebyshev.theta x := by
  have h : PublishedPsiBand := by rw [published_band_same]; exact band
  apply actual_theta_strict_previous h source_finite ?_ hx hX
  intro t ht hT
  simpa only [show (0.94 : ℝ) = 94 / 100 by norm_num] using main t ht hT

theorem exact_deviation_gain {x : ℝ} (hx : 0 ≤ x) :
    deviationLower (8033 / 10000) x - deviationLower (81 / 100) x =
      (67 / 10000 : ℝ) * root x 6 := by
  calc
    _ = massLower (8033 / 10000) x - massLower (81 / 100) x := by
      unfold deviationLower
      ring
    _ = (67 / 10000 : ℝ) * sqrt (root x 3) := exact_mass_gain x
    _ = _ := by rw [root_sqrt_three hx]

theorem actual_source_table_row (band : ButheNumerics.v1.eq_6_2)
    (table : Buthe.v1.table_1_interval_bounds)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ Buthe.v1.table_1)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3)
    (hl : p.1 ≤ x) (hu : x ≤ 2 * p.1) :
    p.2.1 * sqrt x + massLower (81 / 100) x <
      p.2.1 * sqrt x + massLower (8033 / 10000) x ∧
    p.2.1 * sqrt x + massLower (8033 / 10000) x ≤ x - Chebyshev.theta x := by
  have h : PublishedPsiBand := by rw [published_band_same]; exact band
  constructor
  · have strict := mass_gain_positive (lt_of_lt_of_le (by norm_num) hx)
    linarith only [strict]
  · exact actual_signed_row h source_finite hx hX (table p hp x hl hu).1

theorem actual_source_table20 (band : ButheNumerics.v1.eq_6_2)
    (table : Buthe.v1.table_1_interval_bounds)
    {x : ℝ} (hx : 20000000000 ≤ x) (hX : x ≤ 40000000000) :
    -(75 / 100 : ℝ) * sqrt x + massLower (81 / 100) x <
      -(75 / 100 : ℝ) * sqrt x + massLower (8033 / 10000) x ∧
    -(75 / 100 : ℝ) * sqrt x + massLower (8033 / 10000) x ≤ x - Chebyshev.theta x := by
  have hp : ((20000000000 : ℝ), (-(75 / 100) : ℝ), (64 / 100 : ℝ)) ∈
      Buthe.v1.table_1 := by norm_num [Buthe.v1.table_1]
  exact actual_source_table_row band table hp
    (by norm_num at hx ⊢; linarith only [hx])
    (by norm_num at hX ⊢; linarith only [hX]) hx
    (by norm_num; exact hX)

#print axioms published_band_same
#print axioms source_finite
#print axioms root_sqrt_three
#print axioms actual_source_mass
#print axioms actual_source_theta
#print axioms exact_deviation_gain
#print axioms actual_source_table_row
#print axioms actual_source_table20

open Lean in
run_cmd do
  let env ← getEnv
  let roots := #[``RHFrontier.PNT.FinitePsiTheta.Source.published_band_same,
    ``RHFrontier.PNT.FinitePsiTheta.Source.source_finite,
    ``RHFrontier.PNT.FinitePsiTheta.Source.root_sqrt_three,
    ``RHFrontier.PNT.FinitePsiTheta.Source.actual_source_mass,
    ``RHFrontier.PNT.FinitePsiTheta.Source.actual_source_theta,
    ``RHFrontier.PNT.FinitePsiTheta.Source.exact_deviation_gain,
    ``RHFrontier.PNT.FinitePsiTheta.Source.actual_source_table_row,
    ``RHFrontier.PNT.FinitePsiTheta.Source.actual_source_table20]
  for root in roots do
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
      throwError m!"Unexpected axiom in actual theta consumer {root}: {axioms}"
  let edges := #[
    (``RHFrontier.PNT.FinitePsiTheta.Source.source_finite,
      ``RHFrontier.FinitePsiEndpointPV.source_first_psi_08033),
    (``RHFrontier.PNT.FinitePsiTheta.Source.actual_source_mass,
      ``RHFrontier.PNT.FinitePsiTheta.Source.source_finite),
    (``RHFrontier.PNT.FinitePsiTheta.Source.actual_source_theta,
      ``RHFrontier.PNT.FinitePsiTheta.Source.source_finite),
    (``RHFrontier.PNT.FinitePsiTheta.Source.actual_source_table_row,
      ``RHFrontier.PNT.FinitePsiTheta.Source.source_finite),
    (``RHFrontier.PNT.FinitePsiTheta.Source.actual_source_table20,
      ``RHFrontier.PNT.FinitePsiTheta.Source.actual_source_table_row)]
  for (parent, child) in edges do
    let some (.thmInfo info) := env.find? parent | throwError m!"Missing proof {parent}"
    unless info.value.getUsedConstants.contains child do
      throwError m!"Actual source fact is not consumed: {parent} -> {child}"
    logInfo m!"THETA_SOURCE_EDGE {parent} -> {child}"
  logInfo "THETA_SOURCE_CONSUMER_AUDIT_PASS roots=8 edges=5 no-native no-sorry"

end RHFrontier.PNT.FinitePsiTheta.Source
