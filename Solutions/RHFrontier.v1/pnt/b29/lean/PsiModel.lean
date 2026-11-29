/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import PrimeSource
import Mathlib.NumberTheory.Chebyshev

namespace PsiFast
open RHFrontier.FinitePsiPV

def inc (lg : ℕ → ℕ) (p : ℕ) : ℕ × ℕ := if p = 0 then (0,0) else (lg p,1)

def addInc (lg : ℕ → ℕ) (v : ℕ × ℕ) (p : ℕ) : ℕ × ℕ :=
  let d := inc lg p
  (v.1 + d.1, v.2 + d.2)

def totals (lg labels : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 => addInc lg (totals lg labels n) (labels (n+1))

def S : ℕ := 1000000000

def above (n : ℕ) (v : ℕ × ℕ) : ℕ := v.1 + 896 * v.2 - S * n
def below (n : ℕ) (v : ℕ × ℕ) : ℕ := S * (n + 1) - v.1

def up (q a : ℕ) : ℕ := (a + q - 1) / q

def oldCell (n : ℕ) (v : ℕ × ℕ) : Bool :=
  let m := up 1000000 (max (above n v) (below n v))
  m ≤ 2000000 && (m * 250)^2 ≤ (1000 * 201)^2 * n

def endpointCell (n : ℕ) (v : ℕ × ℕ) : Bool :=
  let l := up 1000000 (above n v)
  let r := up 1000000 (below n v)
  l ≤ 2000000 && r ≤ 2000000 &&
    (10 * l)^2 ≤ 8033^2 * n && (10 * r)^2 ≤ 8033^2 * (n+1)

def tightCell (n : ℕ) (v : ℕ × ℕ) : Bool :=
  let l := up 1000 (above n v)
  let r := up 1000 (below n v)
  l^2 ≤ 803236^2 * n && r^2 ≤ 803236^2 * (n+1)

def cellOk (n : ℕ) (v : ℕ × ℕ) : Bool :=
  (n < 101 || n > 10000 || oldCell n v)
  && (n < 101 || n > 12000 || endpointCell n v)
  && (n < 17 || tightCell n v)

/-- Tail-recursive scan of a block, recording the first failing cell or zero. -/
def scan (lg labels : ℕ → ℕ) (check : ℕ → ℕ × ℕ → Bool) :
    ℕ → ℕ → ℕ × ℕ → ℕ × (ℕ × ℕ)
  | 0, _, v => (0, v)
  | fuel+1, n, v =>
    let w := addInc lg v (labels n)
    if check n w then scan lg labels check fuel (n+1) w else (n,w)

theorem scan_spec (lg labels : ℕ → ℕ) (check : ℕ → ℕ × ℕ → Bool) (fuel n : ℕ)
    (hn : 0 < n)
    (h : (scan lg labels check fuel n (totals lg labels (n-1))).1 = 0) :
    (scan lg labels check fuel n (totals lg labels (n-1))).2 =
      totals lg labels (n+fuel-1) ∧
    ∀ i, n ≤ i → i < n + fuel → check i (totals lg labels i) = true := by
  induction fuel generalizing n with
  | zero => simp [scan]; omega
  | succ fuel ih =>
    have hEq : addInc lg (totals lg labels (n-1)) (labels n) = totals lg labels n := by
      cases n with
      | zero => omega
      | succ n => rfl
    simp only [scan, hEq] at h ⊢
    split at h
    next hc =>
      simp only [hc, ite_true]
      have hw := ih (n+1) (by omega) (by simpa using h)
      have h1 : n+1+fuel-1 = n+(fuel+1)-1 := by omega
      refine ⟨by simpa [h1] using hw.1, ?_⟩
      intro i hi hii
      rcases eq_or_lt_of_le hi with rfl | hlt
      · exact hc
      · exact hw.2 i (by omega) (by omega)
    next => simp at h; omega

def result := scan log8 label cellOk 16383 1 (0,0)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem result_ok : result.1 = 0 := by
  decide +kernel

theorem cells (n : ℕ) (hn : 0 < n) (hN : n ≤ 16383) :
    cellOk n (totals log8 label n) = true :=
  (scan_spec log8 label cellOk 16383 1 (by decide) result_ok).2 n (by omega) (by omega)

end PsiFast
