/-
Copyright (c) 2026 Hyunsik Chae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hyunsik Chae
-/
import FanExactBudget
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ButheRepair.FanPomerance.IterationBudget
open Real Finset RealCounts Iteration
open ButheRepair.FanPomerance.Finite

/-- A sufficient mathematical contract, to be instantiated by a proved provider.
It is not asserted as an axiom or promoted as an unverified numerical premise. -/
def UniformEpsilonBudget : Prop := ∀ q r : Nat, q.Prime → r.Prime → 241 ≤ q →
  q ≤ r → r^3 ≤ q^4 → epsilonAt q r * Real.log q ≤ (1/103 : ℝ)

variable (budget : UniformEpsilonBudget)
include budget

theorem weighted_window_bound {x y R : ℝ} {k : Nat} (hk : 3 ≤ k)
    (hy : 241 ≤ y) (hx : x ≤ y^(k+1)) (hR : R^k = x) (hyR : y < R) :
    1 / Real.log R + ∑ p ∈ (Nat.primesLE ⌊R⌋₊).filter (fun p : Nat => y < (p : ℝ)),
        1 / ((p : ℝ) * Real.log p) ≤ factorCap / Real.log y := by
  classical
  let W := (Nat.primesLE ⌊R⌋₊).filter (fun p : Nat => y < (p : ℝ))
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hR0 : 0 ≤ R := by linarith
  have hcap0 : 0 ≤ factorCap := by norm_num [factorCap]
  change 1/Real.log R + ∑ p ∈ W, 1/((p : ℝ)*Real.log p) ≤ factorCap/Real.log y
  by_cases empty : W = ∅
  · rw [empty,Finset.sum_empty,add_zero]
    have hm := one_div_le_one_div_of_le hly (Real.log_le_log hy0 hyR.le)
    exact hm.trans (div_le_div_of_nonneg_right (by norm_num [factorCap] : (1 : ℝ)≤factorCap) hly.le)
  · have nonempty : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr empty
    let q := W.min' nonempty
    let r := W.max' nonempty
    have hqmem : q ∈ W := Finset.min'_mem W nonempty
    have hrmem : r ∈ W := Finset.max'_mem W nonempty
    have hqsrc := Finset.mem_filter.mp hqmem
    have hrsrc := Finset.mem_filter.mp hrmem
    have hqprime := (Nat.mem_primesLE.mp hqsrc.1).2
    have hrprime := (Nat.mem_primesLE.mp hrsrc.1).2
    have hqY : y < (q : ℝ) := hqsrc.2
    have hqlo : 241 ≤ q := by exact_mod_cast (show (241 : ℝ)≤q by linarith)
    have hqr : q ≤ r := Finset.min'_le W r hrmem
    have hrFloor : (r : ℝ) ≤ (⌊R⌋₊ : Nat) := by
      exact_mod_cast (Nat.mem_primesLE.mp hrsrc.1).1
    have hrR : (r : ℝ) ≤ R := hrFloor.trans (Nat.floor_le hR0)
    have hpower : (r : ℝ)^k ≤ (q : ℝ)^(k+1) := by
      calc
        (r : ℝ)^k ≤ R^k := pow_le_pow_left₀ (Nat.cast_nonneg r) hrR k
        _ = x := hR
        _ ≤ y^(k+1) := hx
        _ ≤ (q : ℝ)^(k+1) := pow_le_pow_left₀ hy0.le hqY.le _
    have hcube := cube_condition_of_power hqprime hrprime hqr hk hpower
    have epsilon := budget q r
      hqprime hrprime hqlo hqr hcube
    have window : W = (Nat.primesLE r).filter (q ≤ ·) := by
      ext p
      constructor
      · intro hp
        have hs := Finset.mem_filter.mp hp
        apply Finset.mem_filter.mpr
        exact ⟨Nat.mem_primesLE.mpr ⟨Finset.le_max' W p hp,(Nat.mem_primesLE.mp hs.1).2⟩,
          Finset.min'_le W p hp⟩
      · intro hp
        have hs := Finset.mem_filter.mp hp
        have hrange := Nat.mem_primesLE.mp hs.1
        apply Finset.mem_filter.mpr
        refine ⟨Nat.mem_primesLE.mpr ⟨hrange.1.trans (Nat.mem_primesLE.mp hrsrc.1).1,hrange.2⟩,?_⟩
        exact hqY.trans_le (by exact_mod_cast hs.2)
    have hlq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hqprime.one_lt)
    have hlr : 0 < Real.log (r : ℝ) := Real.log_pos (by exact_mod_cast hrprime.one_lt)
    have hrpos : (0 : ℝ)<r := by exact_mod_cast hrprime.pos
    have hIR := one_div_le_one_div_of_le hlr (Real.log_le_log hrpos hrR)
    calc
      1/Real.log R + ∑ p ∈ W, 1/((p : ℝ)*Real.log p)
        ≤ 1/Real.log r + ∑ p ∈ W, 1/((p : ℝ)*Real.log p) := by linarith
      _ = 1/Real.log q + epsilonAt q r := by rw [window]; unfold epsilonAt; ring
      _ = (1+epsilonAt q r*Real.log q)/Real.log q := by field_simp <;> ring
      _ ≤ factorCap/Real.log q := by
        apply div_le_div_of_nonneg_right _ hlq.le
        unfold factorCap
        linarith
      _ ≤ factorCap/Real.log y := div_le_div_of_nonneg_left hcap0 hly
        (Real.log_le_log hy0 hqY.le)

/-- Actual real rough-count stage propagation, proved from Buchstab and endpoint continuity. -/
theorem stage_successor {k : Nat} {c : ℝ} (hk : 3 ≤ k) (hc : 0 ≤ c)
    (bound : OpenBound k c) : OpenBound (k+1) (c*factorCap) := by
  classical
  intro x y hy h2 hnext
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := (pow_pos hy0 2).trans_le h2
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have closed := closed_of_open hk bound
  by_cases old : x ≤ y^k
  · have hb := closed x y hy h2 old
    have hcap : c ≤ c*factorCap := by
      have hh : (1 : ℝ) ≤ factorCap := by norm_num [factorCap]
      nlinarith
    exact hb.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcap hx0.le) hly.le)
  · obtain ⟨R,hyR,hR,hR2⟩ := cutoff_exists hk hy (lt_of_not_ge old)
    have base := closed x R (hy.trans hyR.le) hR2 hR.ge
    have children : ∀ p ∈ (Nat.primesLE ⌊R⌋₊).filter (fun p : Nat => y < (p : ℝ)),
        (PhiLeft (x/p) p : ℝ) ≤ c*x*(1/((p : ℝ)*Real.log p)) := by
      intro p hp
      have hs := Finset.mem_filter.mp hp
      have prime := (Nat.mem_primesLE.mp hs.1).2
      have hpFloor : (p : ℝ) ≤ (⌊R⌋₊ : Nat) := by exact_mod_cast (Nat.mem_primesLE.mp hs.1).1
      have hpR : (p : ℝ) ≤ R := hpFloor.trans (Nat.floor_le (by linarith : (0 : ℝ)≤R))
      have domains := child_domain hk hy hnext.le hR prime hs.2 hpR
      have hb := prime_left_of_closed closed prime (by linarith [hs.2]) domains.1 domains.2
      calc
        (PhiLeft (x/p) p : ℝ) ≤ c*(x/p)/Real.log p := hb
        _ = c*x*(1/((p : ℝ)*Real.log p)) := by ring
    have weighted := weighted_window_bound budget hk hy hnext.le hR hyR
    rw [real_buchstab hx0.le hy0.le hyR.le]
    push_cast
    calc
      (Phi x R : ℝ) + ∑ p ∈ (Nat.primesLE ⌊R⌋₊).filter (fun p : Nat => y < (p : ℝ)),
          (PhiLeft (x/p) p : ℝ)
        ≤ c*x/Real.log R + ∑ p ∈ (Nat.primesLE ⌊R⌋₊).filter (fun p : Nat => y < (p : ℝ)),
          c*x*(1/((p : ℝ)*Real.log p)) := add_le_add base (Finset.sum_le_sum children)
      _ = c*x*(1/Real.log R + ∑ p ∈ (Nat.primesLE ⌊R⌋₊).filter (fun p : Nat => y < (p : ℝ)),
          1/((p : ℝ)*Real.log p)) := by rw [mul_add,Finset.mul_sum]; congr 1; ring
      _ ≤ c*x*(factorCap/Real.log y) := mul_le_mul_of_nonneg_left weighted (mul_nonneg hc hx0.le)
      _ = (c*factorCap)*x/Real.log y := by ring

theorem after_steps (base : OpenBound 3 baseCoefficient) (j : Nat) :
    OpenBound (3+j) (baseCoefficient*factorCap^j) := by
  induction j with
  | zero => simpa only [Nat.add_zero,pow_zero,mul_one] using base
  | succ j ih =>
    have hc : 0 ≤ baseCoefficient*factorCap^j := by
      unfold baseCoefficient factorCap
      positivity
    have step := stage_successor budget (by omega : 3≤3+j) hc ih
    simpa only [Nat.succ_eq_add_one,Nat.add_assoc,pow_succ,mul_assoc] using step

theorem below_eighth_power (base : OpenBound 3 baseCoefficient)
    {x y : ℝ} (hy : 241 ≤ y) (h2 : y^2 ≤ x) (h8 : x < y^8) :
    (Phi x y : ℝ) < finalCoefficient*x/Real.log y := by
  have stage := after_steps budget base 5
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := (pow_pos hy0 2).trans_le h2
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  exact (stage x y hy h2 h8).trans_lt
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right five_factor_numeric hx0) hly)

/-- Generic actual counting propagation. The budget is an explicit proof parameter;
final numerical providers must discharge it rather than leave a new premise. -/
theorem original_iteration_conclusion (base : OpenBound 3 baseCoefficient) (largeU : LargeUInput)
    {x y : ℝ} (hy : 241 ≤ y) (h2 : y^2 ≤ x) :
    (Phi x y : ℝ) < finalCoefficient*x/Real.log y := by
  by_cases h8 : x < y^8
  · exact below_eighth_power budget base hy h2 h8
  · have hy0 : 0 < y := by linarith
    have hx0 : 0 < x := (pow_pos hy0 2).trans_le h2
    have hly : 0 < Real.log y := Real.log_pos (by linarith)
    have hlog := Real.log_le_log (pow_pos hy0 8) (le_of_not_gt h8)
    rw [Real.log_pow] at hlog
    norm_num at hlog
    have hu : (15/2 : ℝ) ≤ Real.log x/Real.log y := by
      apply (le_div_iff₀ hly).mpr
      linarith
    exact largeU x y hx0 hy hu

theorem phi_le_exact_budget (base : OpenBound 3 baseCoefficient)
    {x y : ℝ} (hy : 241 ≤ y) (h2 : y^2 ≤ x) (h8 : x < y^8) :
    (Phi x y : ℝ) ≤ (21733603081216/36227314821875 : ℝ)*x/Real.log y := by
  have count := (after_steps budget base 5) x y hy h2 h8
  rw [ExactBudget.coefficient_eq] at count
  exact count

theorem phi_lt_decimal (base : OpenBound 3 baseCoefficient)
    {x y : ℝ} (hy : 241 ≤ y) (h2 : y^2 ≤ x) (h8 : x < y^8) :
    (Phi x y : ℝ) < (0.599924 : ℝ)*x/Real.log y := by
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := (pow_pos hy0 2).trans_le h2
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  exact (phi_le_exact_budget budget base hy h2 h8).trans_lt
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right ExactBudget.coefficient_lt_decimal hx0) hlog)

end ButheRepair.FanPomerance.IterationBudget
