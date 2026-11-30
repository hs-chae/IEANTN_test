/-
Copyright (c) 2026 Hyunsik Chae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hyunsik Chae
-/
import FanPrimeCountCoverage
import FanFiniteOrderFreeSoundness

/-!
# Actual small-prime Fan–Pomerance coefficient repair

Source: Fan–Pomerance, JNT 254 (2024), pp. 182–183, equations (20)–(23).
The fixed table exhausts the 116 primes 241 ≤ q < 1000 and all 67,951
strict prime pairs q < r with r³ ≤ q⁴.  The separate diagonal theorem covers
r = q, which is possible when r is the largest prime below a real endpoint.

The C source-verified prefix states supply the logarithm words, with their
proved outward errors.  Integer weighted-sum and pair checking is additional
Lean kernel postprocessing, not a separately source-verified weighted C program.
This module establishes the actual numerical factor, not the still separate
rough-number base cases, Buchstab iteration, or the source's large-u theorem.
-/
namespace ButheRepair.FanPomerance.Finite.Actual
open ButheRepair.FanPomerance
open ButheRepair.FanPomerance.Finite

/-- Actual inclusive weighted-prime epsilon: all small primes and all admissible endpoints. -/
theorem small_epsilon {q r : Nat} (hq : q.Prime) (hr : r.Prime)
    (hqlo : 241 ≤ q) (hqhi : q < 1000) (hqr : q ≤ r)
    (hrange : (r : ℝ) ≤ (q : ℝ) ^ (4 / 3 : ℝ)) :
    epsilonAt q r * Real.log q ≤ (1 / 103 : ℝ) := by
  exact OrderFree.small_epsilon_including_diagonal Data.records Data.words_checked
    Data.prefixes_checked Data.pairs_checked Data.coverage_checked
    hq hr hqlo hqhi hqr (admissible_real_endpoint_iff.mp hrange)

/-- Source equation (23)'s strict coefficient comparison, with the diagonal included. -/
theorem small_equation23 {q r : Nat} (hq : q.Prime) (hr : r.Prime)
    (hqlo : 241 ≤ q) (hqhi : q < 1000) (hqr : q ≤ r)
    (hrange : (r : ℝ) ≤ (q : ℝ) ^ (4 / 3 : ℝ)) :
    baseCoefficient * (1 + epsilonAt q r * Real.log q)^5 < finalCoefficient := by
  exact OrderFree.small_equation23_real_endpoints Data.records Data.words_checked
    Data.prefixes_checked Data.pairs_checked Data.coverage_checked
    hq hr hqlo hqhi hqr hrange

end ButheRepair.FanPomerance.Finite.Actual
