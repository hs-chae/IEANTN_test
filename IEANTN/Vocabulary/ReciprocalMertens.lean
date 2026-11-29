/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research
-/
import IEANTN.Vocabulary.SignedArithmetic

/-! Definitions only for actual reciprocal-prime sums and literal BFKNW zero sums.
No analytic source statement is proved by these definitions. -/
noncomputable section
namespace IEANTN.ReciprocalMertens
open Real IEANTN.SignedArithmetic
noncomputable def lambda (x : ℝ) : ℝ := ∑ p ∈ primes x, (p : ℝ)⁻¹
noncomputable def mertensConstant : ℝ := Real.eulerMascheroniConstant +
  ∑' p : ℕ, if p.Prime then Real.log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹ else 0
noncomputable def cubicWeight (s : PaperZero) : ℝ :=
  (zeroMultiplicity s : ℝ) / |s.val.im| ^ 3
noncomputable def cubicMass : ℝ := ∑' s : PaperZero, cubicWeight s
noncomputable def J2 (x : ℝ) : ℝ :=
  ∑' s : PaperZero, (zeroMultiplicity s : ℝ) * x ^ (s.val.re - 1) / |s.val.im| ^ 3
noncomputable def r1 (x : ℝ) : ℝ :=
  2 * x ^ (-(1 / 2 : ℝ)) + (3 / 2 : ℝ) * x ^ (-(2 / 3 : ℝ)) +
    (5 / 4 : ℝ) * x ^ (-(4 / 5 : ℝ))
noncomputable def r2 (x : ℝ) : ℝ :=
  (4 / 3 : ℝ) * x ^ (-(3 / 4 : ℝ)) + (6 / 5 : ℝ) * x ^ (-(5 / 6 : ℝ)) +
    (10 / 9 : ℝ) * x ^ (-(9 / 10 : ℝ))
noncomputable def remainder (x : ℝ) : ℝ :=
  ((Real.log x + 1) / (Real.log x) ^ 2) *
    ((100000002 / 100000000 : ℝ) * r1 x + (94 / 100 : ℝ) * r2 x) +
    (218 / 100 : ℝ) / (x * Real.log x)

noncomputable def massRemainder (x : ℝ) : ℝ :=
  ((log x + 1) / (log x) ^ 2) * (0.04620999 / sqrt x) +
    ((log x + 4) / (log x) ^ 3) * (0.04620999 / sqrt x) + remainder x
noncomputable def thetaError (d x : ℝ) : ℝ :=
  sqrt x * log x * (log x - d) / (8 * π)
noncomputable def rawCurve (d x : ℝ) : ℝ :=
  thetaError d x / (x * log x) + massRemainder x
noncomputable def curve (d x : ℝ) : ℝ :=
  (log x - d) / (8 * π * sqrt x) + massRemainder x

/-- Full Prop15 benchmark with refined Schoenfeld L(L−2) and BOTH sharp
published Lemma21 masses, including m2=.0014591. The improved theorem does not
assume this additional m2 source fact; this coefficient is used for comparison. -/
noncomputable def paperCurve (x : ℝ) : ℝ :=
  (log x - 2) / (8 * π * sqrt x) +
    ((log x + 1) / (log x) ^ 2) * (0.04620999 / sqrt x) +
    ((log x + 4) / (log x) ^ 3) * (0.0014591 / sqrt x) + remainder x

noncomputable def paperGain (x : ℝ) : ℝ :=
  ((log (log x) - 2) / (8 * π) -
    (0.04620999 - 0.0014591) * (log x + 4) / (log x) ^ 3) / sqrt x


noncomputable def finiteCurve (x : ℝ) : ℝ :=
  (1940785 / 1000000 : ℝ) / (sqrt x * log x) + massRemainder x

end IEANTN.ReciprocalMertens
