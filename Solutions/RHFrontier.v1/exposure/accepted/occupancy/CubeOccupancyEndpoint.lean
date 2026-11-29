/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import CubeOccupancyPopulation
import CubeOccupancyFinite

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
noncomputable section
open Real Set
namespace CubeOccupancy
open RH080Next.Explicit

theorem cutoff_integer_exact : exp 14 ∈ Ioo (1202604 : ℝ) 1202605 := by
  have h1 : exp 1 < (2718281829:ℝ)/10^9 := by linarith [exp_one_lt_d9]
  have h2 : (2718281828:ℝ)/10^9 < exp 1 := by linarith [exp_one_gt_d9]
  have hu := pow_lt_pow_left₀ h1 (exp_pos 1).le (by norm_num : (14:ℕ) ≠ 0)
  have hl := pow_lt_pow_left₀ h2 (by norm_num) (by norm_num : (14:ℕ) ≠ 0)
  rw [← exp_nat_mul] at hu hl
  norm_num at hu hl
  exact ⟨by linarith, by linarith⟩

theorem onset_cube {n : ℕ} : exp 42 ≤ aCube n ↔ 1202605 ≤ n := by
  have he : exp 42 = exp 14 ^ 3 := by rw [← exp_nat_mul]; norm_num
  rw [he, aCube, pow_le_pow_iff_left₀ (exp_pos _).le (by positivity) (by norm_num : (3:ℕ) ≠ 0)]
  constructor
  · intro h
    have h' : (1202604 : ℝ) < n := cutoff_integer_exact.1.trans_le h
    have h'' : 1202604 < n := by exact_mod_cast h'
    omega
  · intro h
    exact cutoff_integer_exact.2.le.trans (by exact_mod_cast h)

theorem historical_ceiling_exact {n : ℕ} : bCube n ≤ 4*10^18 ↔ n ≤ 1587400 := by
  constructor
  · intro h
    by_contra! hh
    have hh' : (1587401 : ℝ) ≤ n := by exact_mod_cast (show 1587401 ≤ n by omega)
    have hB : (1587402:ℝ)^3 ≤ bCube n := by
      apply pow_le_pow_left₀ (by norm_num)
      linarith
    have ht : (4*10^18 : ℝ) < (1587402:ℝ)^3 := by norm_num
    exact (not_lt_of_ge h) (ht.trans_le hB)
  · intro hn
    have hr : (n : ℝ) ≤ 1587400 := by exact_mod_cast hn
    have hh : (n:ℝ)+1 ≤ 1587401 := by linarith
    exact (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (n:ℝ)+1) hh 3).trans (by norm_num)

theorem historical_ceiling_bridge {n : ℕ} (hn : n ≤ 1202605) : bCube n ≤ 4*10^18 :=
  historical_ceiling_exact.mpr (by omega)

theorem normalized_width_for_cube {n : ℕ} (hn : 2981 ≤ n) (c : ℝ)
    (_hc0 : 0 ≤ c) (hc : c ≤ 103/100) (x : ℝ) (hx : aCube n ≤ x) (hxB : x ≤ bCube n) :
    c*sqrt x*log x < (42:ℝ)/271*gap n := by
  let z : ℝ := (n:ℝ)+1
  have hn' : (2981:ℝ) ≤ n := by exact_mod_cast hn
  have hz : 2982 ≤ z := by dsimp [z]; linarith
  have hz0 : 0 < z := by linarith
  have hroot : (54 : ℝ) ≤ sqrt z := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hs0 : 0 < sqrt z := by linarith
  have hlog54 : log (54 : ℝ) ≤ 4 := by
    apply (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 54)).mpr
    have he : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
    rw [he]
    exact (by norm_num : (54:ℝ) ≤ (2718281828/10^9)^4).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 4)
  have hLtan := log_le_sub_one_of_pos (by positivity : 0 < sqrt z / 54)
  rw [log_div hs0.ne' (by norm_num)] at hLtan
  have hLs : log (sqrt z) ≤ 4*(sqrt z/54) := by linarith
  have hLz : log z ≤ (8/54)*sqrt z := by
    have he := log_pow (sqrt z) 2
    rw [sq_sqrt hz0.le] at he
    push_cast at he
    linarith
  have hS : sqrt (bCube n) = z*sqrt z := by
    change sqrt (z^3) = _
    rw [show z^3 = (z^2)*z by ring, sqrt_mul (sq_nonneg z), sqrt_sq hz0.le]
  have hL : log (bCube n) = 3*log z := by change log (z^3) = _; rw [log_pow]; norm_num
  have hx0 : 1 ≤ x := by
    have ha : (1:ℝ) ≤ aCube n :=
      (by norm_num : (1:ℝ) ≤ 2981^3).trans (pow_le_pow_left₀ (by norm_num) hn' 3)
    exact ha.trans hx
  have hm : c*sqrt x*log x ≤ (103/100)*sqrt (bCube n)*log (bCube n) :=
    mul_le_mul (mul_le_mul hc (sqrt_le_sqrt hxB) (sqrt_nonneg _) (by norm_num))
      (log_le_log (by linarith) hxB) (log_nonneg hx0) (by positivity)
  have hupper : (103/100)*sqrt (bCube n)*log (bCube n) ≤ (103/225)*z^2 := by
    rw [hS,hL]
    have hh := mul_le_mul_of_nonneg_left hLz (show 0 ≤ (103/100:ℝ)*(z*sqrt z)*3 by positivity)
    calc
      _ ≤ (103/100:ℝ)*(z*sqrt z)*3*(8/54*sqrt z) := by nlinarith only [hh]
      _ = _ := by calc
        _ = (103/225:ℝ)*z*(sqrt z)^2 := by ring
        _ = _ := by rw [sq_sqrt hz0.le]; ring
  have hstrict : (103/225:ℝ)*z^2 < (42:ℝ)/271*gap n := by
    rw [gap_poly]
    dsimp [z]
    nlinarith [sq_nonneg (n:ℝ), sq_nonneg ((n:ℝ)-2981)]
  exact (hm.trans hupper).trans_lt hstrict

theorem pop_cube {n : ℕ} (src : AnalyticSources) (norm : SourceBRFourierNormFive)
    (rh : RiemannHypothesis) (hn : 1202605 ≤ n) :
    ∀ x y : ℝ, aCube n ≤ x → y ≤ bCube n →
      (42 : ℝ)/271 * gap n ≤ y-x → Has 4 x y := by
  intro x y hx hy hw
  have hn0 : 2981 ≤ n := by omega
  have hg : 0 < gap n := by rw [gap_poly]; positivity
  have hxy : x ≤ y := by linarith
  have hW := normalized_width_for_cube hn0 pc (by norm_num [pc]) (by norm_num [pc]) x hx (hxy.trans hy)
  have hp := pop_has_four src norm rh x ((onset_cube.mpr hn).trans hx)
  apply hp.mono le_rfl
  calc
    x + pc*sqrt x*log x ≤ x + (y-x) := by simpa only [add_comm] using add_le_add_left (hW.le.trans hw) x
    _ = y := by ring

theorem all_cubes (hist : HistoricalGap) (src : AnalyticSources)
    (norm : SourceBRFourierNormFive) (rh : RiemannHypothesis)
    {n : ℕ} (hn : 9 ≤ n) : Threshold n := by
  by_cases hs : n < 32
  · exact finite_bridge hn hs
  · intro x y hx hy hw
    by_cases hB : 1202605 ≤ n
    · exact pop_cube src norm rh hB x y hx hy hw.le
    · exact hist_cube hist (by omega) (historical_ceiling_bridge (by omega)) x y hx hy hw.le

theorem counter_9 : ¬ Has 4 887 929 := by
  intro h
  obtain ⟨s,hs,hp⟩ := h
  have htest : ∀ p ∈ Finset.Ioo 887 929, Nat.Prime p → p ∈ ({907,911,919} : Finset ℕ) :=
    by decide +kernel
  have hsub : s ⊆ ({907,911,919} : Finset ℕ) := by
    intro p hps
    obtain ⟨hpr,hlo,hhi⟩ := hp p hps
    exact htest p (Finset.mem_Ioo.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩) hpr
  have hm := Finset.card_le_card hsub
  rw [hs] at hm
  norm_num at hm

theorem counter_8 : ¬ Has 4 523 563 := by
  intro h
  obtain ⟨s,hs,hp⟩ := h
  have htest : ∀ p ∈ Finset.Ioo 523 563, Nat.Prime p → p ∈ ({541,547,557} : Finset ℕ) :=
    by decide +kernel
  have hsub : s ⊆ ({541,547,557} : Finset ℕ) := by
    intro p hps
    obtain ⟨hpr,hlo,hhi⟩ := hp p hps
    exact htest p (Finset.mem_Ioo.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩) hpr
  have hm := Finset.card_le_card hsub
  rw [hs] at hm
  norm_num at hm

def UniformThreshold (a : ℕ) (lambda : ℝ) : Prop :=
  ∀ n : ℕ, a ≤ n → ∀ x y : ℝ, aCube n ≤ x → y ≤ bCube n →
    lambda * gap n ≤ y-x → Has 4 x y

/-- The sharp normalized length for the entire cube ray beginning at 9.
    The infimum is not attained; the interval (887,929) is a strict counterexample. -/
theorem uniform_iff (hist : HistoricalGap) (src : AnalyticSources)
    (norm : SourceBRFourierNormFive) (rh : RiemannHypothesis) (lambda : ℝ) :
    UniformThreshold 9 lambda ↔ (42:ℝ)/271 < lambda := by
  constructor
  · intro h
    by_contra! hle
    apply counter_9
    apply h 9 (by omega) 887 929 (by norm_num [aCube]) (by norm_num [bCube])
    norm_num [gap_poly]
    linarith
  · intro h n hn x y hx hy hw
    have hg : 0 < gap n := by rw [gap_poly]; positivity
    exact all_cubes hist src norm rh hn x y hx hy ((mul_lt_mul_of_pos_right h hg).trans_le hw)

/-- The least first cube for a uniform four-prime guarantee at one sixth. -/
theorem onset_sixth_iff (hist : HistoricalGap) (src : AnalyticSources)
    (norm : SourceBRFourierNormFive) (rh : RiemannHypothesis) (m : ℕ) :
    UniformThreshold m (1/6) ↔ 9 ≤ m := by
  constructor
  · intro h
    by_contra! hlt
    apply counter_8
    exact h 8 (by omega) 523 563 (by norm_num [aCube])
      (by norm_num [bCube]) (by norm_num [gap_poly])
  · intro hm n hn x y hx hy hw
    exact (uniform_iff hist src norm rh (1/6)).2 (by norm_num) n (hm.trans hn) x y hx hy hw

#print axioms all_cubes
#print axioms uniform_iff
#print axioms onset_sixth_iff
end CubeOccupancy
