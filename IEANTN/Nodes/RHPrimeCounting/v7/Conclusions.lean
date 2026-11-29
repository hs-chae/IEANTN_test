/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Nodes.RHPrimeCounting.v6.Conclusions
import IEANTN.Nodes.RHSmoothing.v3.Conclusions

/-! Signed ordinary-prime recovery from the actual prime-square contribution.
The underlying providers are the unchanged box ψ bound, compensated J error and
v6 prime-power feedback. Li is exactly the integral from2. The principal-value
li(2) offset is retained in both signs and cancels only in the interval formula.
This node is an original conditional derivation, not a new published RH theorem. -/
namespace RHPrimeCounting.v7
open Real IEANTN

noncomputable def squareLower (L : ℝ) : ℝ :=
  (exp (L / 2) - sqrt (exp (L / 2)) * RHOcticEvolution.boxBound (L / 2)) / L

noncomputable def psiError (L : ℝ) : ℝ :=
  exp (L / 2) / L * RHOcticEvolution.boxBound L

noncomputable def signedLower (L : ℝ) : ℝ :=
  -psiError L - v5.profile L - v6.effectiveRemainder L + IEANTN.li 2

noncomputable def signedUpper (L : ℝ) : ℝ :=
  psiError L + v5.profile L - squareLower L + IEANTN.li 2

noncomputable def intervalLower (A B : ℝ) : ℝ :=
  IEANTN.Li (exp B) - IEANTN.Li (exp A) + signedLower B - signedUpper A

noncomputable def previousIntervalLower (A B : ℝ) : ℝ :=
  IEANTN.Li (exp B) - IEANTN.Li (exp A) -
    v6.piEnvelope RHOcticEvolution.boxBound A - v6.piEnvelope RHOcticEvolution.boxBound B

/-- The actual J−π observable has the explicit positive prime-square lower bound. -/
def prime_power_lower : Prop := ∀ L : ℝ, 70 ≤ L →
  squareLower L ≤ riemannPrimeCounting (exp L) - primeCounting (exp L)

/-- Both actual signed Li-from2 errors, preserving the same source inputs. -/
def signed_Li : Prop := ∀ L : ℝ, 70 ≤ L →
  signedLower L ≤ primeCounting (exp L) - IEANTN.Li (exp L) ∧
    primeCounting (exp L) - IEANTN.Li (exp L) ≤ signedUpper L

/-- Literal count of primes in the right-closed interval(exp A,exp B]. -/
def signed_interval : Prop := ∀ A B : ℝ, 70 ≤ A → A ≤ B →
  intervalLower A B ≤ primeCounting (exp B) - primeCounting (exp A)

/-- Strict whole-function upper-envelope gain, on the complete real70-ray. -/
def upper_improvement : Prop := ∀ L : ℝ, 70 ≤ L →
  signedUpper L < v6.piEnvelope RHOcticEvolution.boxBound L

/-- The correlated interval budget improves the old complete v6 expression by>4. -/
def interval_strict_gain : Prop := ∀ A B : ℝ, 70 ≤ A → A ≤ B →
  4 < intervalLower A B - previousIntervalLower A B

/-- An actual prime-count consumer of the new bound and strict budget gain. -/
def interval_improves : Prop := ∀ A B : ℝ, 70 ≤ A → A ≤ B →
  previousIntervalLower A B + 4 < primeCounting (exp B) - primeCounting (exp A)

/-- Actual ordinaryπ is bounded by the strictly smaller whole function. -/
def upper_actual_consumer : Prop := ∀ L : ℝ, 70 ≤ L →
  primeCounting (exp L) - IEANTN.Li (exp L) ≤ signedUpper L ∧
    signedUpper L < v6.piEnvelope RHOcticEvolution.boxBound L

end RHPrimeCounting.v7
