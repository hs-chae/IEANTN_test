/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import IEANTN.Vocabulary.RoughPrimeFactors

/-!
Corrected all-real theta inputs and selected four-paper consumers. Finite
conclusions use source-first replacement C programs plus kernel postprocessing.
Global conclusions retain named published psi inputs. The original refuted
all-real theta assertion is never an input to an accepted solution.
-/

namespace ButheRepair.v1
open Real Finset

/-- Excluded left limit at1427, using its pre-jump prefix theta(1426). -/
noncomputable def optimumCoefficient : ℝ := (1427-Chebyshev.theta 1426)/sqrt 1427

/-- Source-executed prefix refutation of Büthe2018 Theorem2(1.6), p1992.
It makes no claim about the cause in the original implementation. -/
def counterexample : Prop := (39/20 : ℝ)*sqrt ((2853 : ℝ)/2) <
  (2853 : ℝ)/2-Chebyshev.theta ((2853 : ℝ)/2)

/-- Corrected1.95 at every real point of[1427,10^7], including both endpoints. -/
def finite_upper_195 : Prop := ∀ x : ℝ, 1427 ≤ x → x ≤ (10 : ℝ)^7 →
  x-Chebyshev.theta x ≤ (39/20 : ℝ)*sqrt x

/-- Retained source states and block moments preserve a positive signed deficit. -/
def finite_lower_005 : Prop := ∀ x : ℝ, 1000 ≤ x → x ≤ (10 : ℝ)^7 →
  (1/20 : ℝ)*sqrt x ≤ x-Chebyshev.theta x

/-- Rigorous outward bracket for the exact coefficient. -/
def optimum_bracket : Prop := (1963621 : ℝ)/1000000 < optimumCoefficient ∧
  optimumCoefficient < 19636265/10000000

/-- Exact least coefficient on[1423,10^7]. The strict pointwise bound shows
a nonattained supremum, not a maximum at the prime1427. -/
def finite_exact_optimum : Prop :=
  (∀ x : ℝ, 1423 ≤ x → x ≤ (10 : ℝ)^7 →
    x-Chebyshev.theta x < optimumCoefficient*sqrt x) ∧
  (∀ c : ℝ, (∀ x : ℝ, 1423 ≤ x → x ≤ (10 : ℝ)^7 →
    x-Chebyshev.theta x ≤ c*sqrt x) → optimumCoefficient ≤ c)

/-- Exact least onset for coefficient1.95 on the finite domain. -/
def finite_least_onset : Prop := finite_upper_195 ∧
  (∀ a : ℝ, a < 1427 → ∃ x : ℝ, a ≤ x ∧ x ≤ (10 : ℝ)^7 ∧
    (39/20 : ℝ)*sqrt x < x-Chebyshev.theta x)

/-- Conditional join through10^19, using eq6.2, globalpsi and Table1.
Source-first re-verification of the original high-range tables remains open. -/
def global_upper_195 : Prop := ∀ x : ℝ, 1427 ≤ x → x ≤ (10 : ℝ)^19 →
  x-Chebyshev.theta x ≤ (39/20 : ℝ)*sqrt x

/-- Signed lower join uses eq6.2 and globalpsi, with no Table1 input. -/
def global_lower_005 : Prop := ∀ x : ℝ, 1000 ≤ x → x ≤ (10 : ℝ)^19 →
  (1/20 : ℝ)*sqrt x ≤ x-Chebyshev.theta x

/-- Exact least coefficient on[1423,10^19], conditional on eq6.2 and globalpsi.
The table-free tail cap1.96 is strictly below the finite obstruction. -/
def global_exact_optimum : Prop :=
  (∀ x : ℝ, 1423 ≤ x → x ≤ (10 : ℝ)^19 →
    x-Chebyshev.theta x < optimumCoefficient*sqrt x) ∧
  (∀ c : ℝ, (∀ x : ℝ, 1423 ≤ x → x ≤ (10 : ℝ)^19 →
    x-Chebyshev.theta x ≤ c*sqrt x) → optimumCoefficient ≤ c)

/-- Exact onset conditional on the three preserved high-range inputs. -/
def global_least_onset : Prop := global_upper_195 ∧
  (∀ a : ℝ, a < 1427 → ∃ x : ℝ, a ≤ x ∧ x ≤ (10 : ℝ)^19 ∧
    (39/20 : ℝ)*sqrt x < x-Chebyshev.theta x)

/-- Lee--Nosal arXiv2312.05628v4, equation25 and Theorem1.2 finite bridge.
Only the separate globalpsi input remains; this is not its RH analytic tail. -/
def lee_finite_bridge : Prop := ∀ x : ℝ, 2657 ≤ x → x ≤ (10 : ℝ)^19 →
  |Chebyshev.theta x-x| ≤ sqrt x*log x*(log x-log (log x))/(8*Real.pi)

/-- Concrete Axler short-interval consumer with the proved analytic threshold.
This restricted conditional result does not improve the published full global
onset19,035,709,163 in Theorem1. -/
def axler_prime_interval : Prop := ∀ x : ℝ, 22560200000 ≤ x → x ≤ (10 : ℝ)^19 →
  ∃ p : ℕ, p.Prime ∧ x-(3/20 : ℝ)*x/log x^3 < (p : ℝ) ∧ (p : ℝ) ≤ x

/-- Actual LP Lemma4.1 weight1/t on(2000,2100] from retained C prefixes.
This is not either of the paper's large smooth-number examples. -/
def lp_weighted_block : Prop :=
  let s : ℝ := ∑ p ∈ Ioc (2000 : ℕ) 2100,
    (if p.Prime then Real.log p else 0)/(p : ℝ)
  (1271/25000 : ℝ) ≤ s ∧ s ≤ 267/5000

/-- Actual LP section4.1 saddle observable at exponent1/2 on(2000,2100]. -/
def lp_sigma1_half_block : Prop :=
  let s : ℝ := ∑ p ∈ Ioc (2000 : ℕ) 2100,
    (if p.Prime then Real.log p else 0)/((p : ℝ)^(1/2 : ℝ)-1)
  (119/50 : ℝ) ≤ s ∧ s ≤ 49/20

/-- Fan--Pomerance p183 equation23 for every admissible prime pair. The sum
includes q. Abel uses log(p)/(p log²p), hence the actual summand1/(p log p).
This coefficient contract is distinct from the full Phi counting theorem. -/
def fan_equation23 : Prop := ∀ q r : ℕ, q.Prime → r.Prime → 241 ≤ q → q ≤ r →
  r^3 ≤ q^4 →
  (57163/100000 : ℝ)*(1+(-1/log q+1/log r+
    ∑ p ∈ (Nat.primesLE r).filter (q ≤ ·), 1/((p : ℝ)*log p))*log q)^5 < 3/5

/-- Actual real rough-number conclusion for y≥241. All five repaired Buchstab
steps are proved; original Section5 base and Section4 large-u inputs are explicit
graph dependencies, along with the three original numerical literature roots. -/
def fan_rough_241 : Prop := ∀ x y : ℝ, 241 ≤ y → y^2 ≤ x →
  (IEANTN.roughPrimeCount x y : ℝ) < (3/5 : ℝ)*x/log y

/-- Repaired all-range numerical budget for the real Buchstab iteration.
The source-first finite providers and the separate globalpsi/BKLNW inputs prove
this contract without the original finitepsi equation6.2 or Table1. -/
def fan_epsilon_budget : Prop := ∀ q r : ℕ, q.Prime → r.Prime → 241 ≤ q → q ≤ r →
  r^3 ≤ q^4 → (-1/log q+1/log r+
    ∑ p ∈ (Nat.primesLE r).filter (q ≤ ·), 1/((p : ℝ)*log p))*log q ≤ 1/103

/-- Generic actual-count consumer of the preceding budget and the original
Section5 base/Section4 large-u source inputs. The repaired recurrence, real
cutoff handling and every one of its five steps are proved in the solution. -/
def fan_rough_from_budget : Prop := fan_rough_241

end ButheRepair.v1
