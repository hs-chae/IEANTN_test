/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import IEANTN.Nodes.RHWeightedPopulation.v2.Conclusions
import IEANTN.Nodes.RHAsymptoticGaussian.v4.Conclusions
noncomputable section
open Real Filter IEANTN.CMSFunctional
namespace RHWeightedPopulation.v3

def populationLine (α : ℝ) : ℝ := 9438 / 10000 + (11199 / 10000) * α

def gaussianLeading (α : ℝ) : ℝ := (20582561296 / 24680948495 : ℝ) * (1 + 2 * α)

/-- All four existing attained v2 curves plus the epsilon-Gaussian branch. -/
def oldCombined (α ε : ℝ) : ℝ := min (RHWeightedPopulation.v2.fourFrontier α)
  (gaussianLeading α + ε)

def combinedFrontier (α ε : ℝ) : ℝ := min (oldCombined α ε) (populationLine α)

def legacyThreeFrontier (α : ℝ) : ℝ := min (RHWeightedPopulation.v2.threeFrontier α)
  (populationLine α)

/-- Retain every member of the existing analytic family, including its positive slack. -/
def familyFrontier (m : ℕ) (δ α ε : ℝ) : ℝ := min (combinedFrontier α ε)
  (RHAnalyticFlatPopulation.v1.familyWidth m α + δ)

/-- Preserve the original adaptive analytic tail with its nested eventual
quantifiers and positive eta. The new norm chain is not a label for the
kernel-only analytic/Gaussian branches of this hybrid. -/
def adaptiveFrontier (η ε α : ℝ) : ℝ := min
  (RHWeightedPopulation.v2.adaptiveFrontier η α)
  (min (gaussianLeading α + ε) (populationLine α))

/-- New fixed-witness curve; its supporting norm node is genuinely consumed. -/
def population_curve : Prop := ∀ α : ℝ, 0 ≤ α → GoodCoefficient α (populationLine α)

def density_one : Prop := GoodCoefficient 1 (20637 / 10000 : ℝ)

def population_count : Prop := ∀ α : ℝ, 0 ≤ α → ∀ᶠ x : ℝ in atTop,
  α * sqrt x < (halfOpenCount (populationLine α) x : ℝ)

def legacy_three_frontier_curve : Prop := ∀ α : ℝ, 0 ≤ α → GoodCoefficient α (legacyThreeFrontier α)

/-- Exact minimum retaining the four existing attained v2 curves and the
positive-epsilon Gaussian allowance. Each fixed parameter has its own onset. -/
def combined_frontier_curve : Prop := ∀ α : ℝ, 0 ≤ α → ∀ ε : ℝ, 0 < ε →
  GoodCoefficient α (combinedFrontier α ε)

def combined_frontier_count : Prop := ∀ α : ℝ, 0 ≤ α → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ x : ℝ in atTop, α * sqrt x < (halfOpenCount (combinedFrontier α ε) x : ℝ)

def family_frontier_curve : Prop := ∀ m : ℕ, 0 < m → ∀ δ : ℝ, 0 < δ →
  ∀ α : ℝ, 0 ≤ α → ∀ ε : ℝ, 0 < ε →
    GoodCoefficient α (familyFrontier m δ α ε)

def family_frontier_count : Prop := ∀ m : ℕ, 0 < m → ∀ δ : ℝ, 0 < δ →
  ∀ α : ℝ, 0 ≤ α → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ x : ℝ in atTop, α * sqrt x < (halfOpenCount (familyFrontier m δ α ε) x : ℝ)

/-- Exact strict gain domain against the retained fixed old/Gaussian envelope.
This is not an optimality, best-known, or finite-onset statement. -/
def strict_gain_domain : Prop := ∀ α ε : ℝ, 0 ≤ ε →
  (combinedFrontier α ε < oldCombined α ε ↔
    (92738255 / 385757839 : ℝ) < α ∧ α < (5436 / 1597 : ℝ))

def adaptive_frontier_curve : Prop := ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ α : ℝ in atTop, GoodCoefficient α (adaptiveFrontier η ε α)

def adaptive_frontier_count : Prop := ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ α : ℝ in atTop, ∀ᶠ x : ℝ in atTop,
    α * sqrt x < (halfOpenCount (adaptiveFrontier η ε α) x : ℝ)

end RHWeightedPopulation.v3
