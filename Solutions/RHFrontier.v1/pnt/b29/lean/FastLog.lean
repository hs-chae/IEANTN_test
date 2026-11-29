/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import FiniteLogBounds
import Mathlib.Tactic

namespace PsiFast
open RHFrontier.FinitePsiPV
open Finset

def atanh8 (z : ℕ) : ℕ := Model.atanhLoop 8 z z 0 0

theorem term_mono {z w t u : ℕ} (h : z ≤ w) (g : t ≤ u) :
    Model.termStep z t ≤ Model.termStep w u := by
  simp only [Model.termStep]
  gcongr

theorem power_mono (j : ℕ) {z w : ℕ} (h : z ≤ w) :
    Model.quantizedPower z j ≤ Model.quantizedPower w j := by
  induction j with
  | zero => exact h
  | succ j ih => simp only [LogBounds.quantizedPower_succ]; exact term_mono h ih

theorem omitted (z j : ℕ) (hz : z ≤ 333333333) (h8 : 8 ≤ j) (h14 : j < 14) :
    Model.quantizedPower z j / (2 * j + 1) = 0 := by
  have h := power_mono j hz
  have hj : j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
  apply Nat.div_eq_of_lt
  refine lt_of_le_of_lt h ?_
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem atanh8_eq (z : ℕ) (hz : z ≤ 333333333) : atanh8 z = Model.atanhLower z := by
  rw [atanh8, Model.atanhLoop_eq_sum, Model.atanhLower_eq_sum]
  simp only [Nat.zero_add, Model.quantizedPower]
  congr 1
  apply sum_subset (range_mono (by decide : 8 ≤ 14))
  intro j hj hj'
  exact omitted z j hz (by simpa using hj') (mem_range.mp hj)

theorem eight_sharp : Model.atanhLoop 7 333333333 333333333 0 0 ≠ Model.atanhLower 333333333 := by
  decide

def log8 (n : ℕ) : ℕ :=
  let pe := Model.binaryScale (n + 1) n 1 0
  pe.2 * 693147170 + atanh8 (1000000000 * (n - pe.1) / (n + pe.1))

theorem log8_eq (n : ℕ) (hn : 2 ≤ n) (hN : n ≤ 16383) : log8 n = Model.logLower n := by
  obtain ⟨_, hp, hq, _⟩ := LogBounds.binaryScale_spec_16383 n hn hN
  let p := (Model.binaryScale (n + 1) n 1 0).1
  have hpb : 0 < n + p := by omega
  have hratio : 1000000000 * (n - p) / (n + p) ≤ 333333333 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hpb).2
    change n < 2 * p at hq
    omega
  have hc : Model.atanhLower 333333333 = 693147170 := by decide
  simp only [log8, Model.logLower]
  rw [atanh8_eq _ hratio, hc]

theorem log8_spec (n : ℕ) (hn : 2 ≤ n) (hN : n ≤ 16383) :
    (log8 n : ℝ) / 1000000000 ≤ Real.log n ∧
    Real.log n ≤ ((log8 n : ℝ) + 896) / 1000000000 := by
  rw [log8_eq n hn hN]
  exact LogBounds.logLower_spec n hn hN

end PsiFast
