/-
Copyright (c) 2026 Hyunsik Chae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hyunsik Chae
-/
import FanFiniteArithmetic

/-! Exact integer postprocessing certificates for all small-prime Fan cases. -/
namespace ButheRepair.FanPomerance.Finite

structure PrimeWord where
  p : Nat
  word : Nat
  inverseHigh : Nat
  inverseLow : Nat
  weight : Nat
  prefixSum : Nat
  deriving Repr, DecidableEq

 def rowOK (r : PrimeWord) : Bool := decide
  (r.p.Prime ∧ r.p ≤ 10000 ∧ r.word = RHFrontier.FinitePsiPV.Model.logLower r.p ∧
    r.inverseHigh = invHigh r.word ∧ r.inverseLow = invLow (r.word+896) ∧
      r.weight = invHigh (r.p*r.word))

 def prefixValue (xs : List PrimeWord) (n : Nat) : Nat :=
  (xs.map (fun r => if r.p ≤ n then r.weight else 0)).sum

 def prefixOK (xs : List PrimeWord) (r : PrimeWord) : Bool :=
  decide (r.prefixSum = prefixValue xs r.p)

 def pairOK (q r : PrimeWord) : Bool :=
  if q.p < r.p ∧ r.p^3 ≤ q.p^4 then
    decide ((r.inverseHigh+r.prefixSum+q.weight-(q.inverseLow+q.prefixSum)) *
      (q.word+896) * 103 ≤ scale^2)
  else true

 def selectedOK (xs : List PrimeWord) (q : PrimeWord) : Bool :=
  if 241 ≤ q.p ∧ q.p < 1000 then xs.all (pairOK q) else true

noncomputable def epsilonAt (q r : Nat) : ℝ :=
  -1 / Real.log q + 1 / Real.log r +
    ∑ p ∈ (Nat.primesLE r).filter (q ≤ ·), 1 / ((p : ℝ) * Real.log p)

 def upperWeight (p : Nat) : Nat := invHigh (p * RHFrontier.FinitePsiPV.Model.logLower p)
 def upperPrefix (n : Nat) : Nat := ∑ p ∈ Nat.primesLE n, upperWeight p

end ButheRepair.FanPomerance.Finite
