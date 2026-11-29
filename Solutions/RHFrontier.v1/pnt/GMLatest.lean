/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Nodes.RHPrimeCounting.v1.Conclusions
import Mathlib
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Grenié--Molteni arXiv1312.4465v5, Theorem1.1, Q specialization,
PDFp3. The latest published input deletes both extra v4 terms. This source
predicate remains an explicit literature hypothesis, not a Lean axiom.
The finite Mangoldt/integral identification reuses the existing generic proof
from ActualGMPrimitive without importing any unrelated inequality claims. -/
namespace RHFrontier.PNT.GMLatest
open Real Set Finset MeasureTheory Filter

noncomputable def envelope (x : ℝ) : ℝ :=
  (231 / 5000 : ℝ) * x * sqrt x + (919 / 500 : ℝ) * x

def Source : Prop := RH.v1.hypothesis →
  ∀ x : ℝ, 3 ≤ x → |RHPrimeCounting.v1.primitive x| ≤ envelope x

lemma primitive_eq_fixed {x b : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b) :
    RHPrimeCounting.v1.primitive x =
      (∑ n ∈ Finset.Icc 0 ⌊b⌋₊, (ArithmeticFunction.vonMangoldt n:ℝ)*max 0 (x-n))-x^2/2 := by
  have hsub : Finset.Icc 0 ⌊x⌋₊ ⊆ Finset.Icc 0 ⌊b⌋₊ := by
    intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1,hn.2.trans (Nat.floor_le_floor hxb)⟩
  have he : (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n:ℝ)*(x-n))=
      ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n:ℝ)*max 0 (x-n) := by
    apply sum_congr rfl
    intro n hn
    have hnle : (n:ℝ) ≤ x := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hx)
    rw [max_eq_right (by linarith : 0 ≤ x-n)]
  unfold RHPrimeCounting.v1.primitive
  rw [he]
  congr 1
  apply sum_subset hsub
  intro n hn hnnot
  have hnf : ⌊x⌋₊ < n := by
    simp only [Finset.mem_Icc] at hn hnnot
    omega
  have hxn : x < n := (Nat.floor_lt hx).mp hnf
  rw [max_eq_left (by linarith : x-n ≤ 0),mul_zero]

lemma primitive_continuousOn {a b : ℝ} (ha : 0 ≤ a) :
    ContinuousOn RHPrimeCounting.v1.primitive (Set.Icc a b) := by
  have hc : Continuous (fun x : ℝ =>
      (∑ n ∈ Finset.Icc 0 ⌊b⌋₊, (ArithmeticFunction.vonMangoldt n:ℝ)*max 0 (x-n))-x^2/2) := by
    fun_prop
  apply hc.continuousOn.congr
  intro x hx
  exact primitive_eq_fixed (ha.trans hx.1) hx.2

lemma primitive_right_derivative {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt RHPrimeCounting.v1.primitive (Chebyshev.psi x-x) (Set.Ioi x) x := by
  let f : ℝ → ℝ := fun y =>
    (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n:ℝ)*(y-n))-y^2/2
  have hd : HasDerivAt f (Chebyshev.psi x-x) x := by
    have hs := HasDerivAt.sum (u:=Finset.Icc 0 ⌊x⌋₊) (fun n hn =>
      ((hasDerivAt_id x).sub_const (n:ℝ)).const_mul (ArithmeticFunction.vonMangoldt n:ℝ))
    have h := hs.sub (((hasDerivAt_id x).pow 2).div_const 2)
    convert! h using 1
    · funext y
      simp [f]
    · simp [Chebyshev.psi_eq_sum_Icc]
  have he : RHPrimeCounting.v1.primitive =ᶠ[nhdsWithin x (Set.Ioi x)] f := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (Nat.lt_floor_add_one x))] with y hy hyu
    have hy0 : 0 ≤ y := hx.trans (le_of_lt hy)
    have hf : ⌊y⌋₊=⌊x⌋₊ := (Nat.floor_eq_iff hy0).mpr
      ⟨(Nat.floor_le hx).trans (le_of_lt hy),hyu⟩
    simp [RHPrimeCounting.v1.primitive,f,hf]
  exact hd.hasDerivWithinAt.congr_of_eventuallyEq he rfl

/-- Exact literal GM primitive, including ordinary endpoint conventions. -/
theorem primitive_eq_integral {x : ℝ} (hx : 0 ≤ x) :
    RHPrimeCounting.v1.primitive x = ∫ t in (0:ℝ)..x, Chebyshev.psi t-t := by
  have hc : ContinuousOn RHPrimeCounting.v1.primitive (Set.uIcc 0 x) := by
    rw [Set.uIcc_of_le hx]
    exact primitive_continuousOn le_rfl
  have hd : ∀ t ∈ Set.Ioo (min 0 x) (max 0 x),
      HasDerivWithinAt RHPrimeCounting.v1.primitive (Chebyshev.psi t-t) (Set.Ioi t) t := by
    intro t ht
    rw [min_eq_left hx,max_eq_right hx] at ht
    exact primitive_right_derivative ht.1.le
  have hi : IntervalIntegrable (fun t : ℝ => Chebyshev.psi t-t) volume 0 x :=
    Chebyshev.psi_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable 0 x)
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right hc hd hi
  simpa [RHPrimeCounting.v1.primitive] using h.symm


#print axioms primitive_eq_integral

theorem latest_implies_v4 (source : Source) : RHPrimeCounting.v1.gm_source := by
  intro rh x hx
  have bound := source rh x hx
  have positive : 0 < x := by linarith only [hx]
  have remainder : 0 ≤ (5097 / 10000 : ℝ) / x := by positivity
  unfold envelope at bound
  unfold RHPrimeCounting.v1.primitiveEnvelope
  linarith only [bound, remainder]

theorem envelope_strict_gain {x : ℝ} (hx : 3 ≤ x) :
    (19851 / 10000 : ℝ) < RHPrimeCounting.v1.primitiveEnvelope x - envelope x := by
  have positive : 0 < x := by linarith only [hx]
  have remainder : 0 < (5097 / 10000 : ℝ) / x := by positivity
  unfold RHPrimeCounting.v1.primitiveEnvelope envelope
  linarith only [remainder]

#print axioms latest_implies_v4
#print axioms envelope_strict_gain

theorem actual_psi_upper (source : Source) (rh : RH.v1.hypothesis)
    {x h : ℝ} (hx : 3 ≤ x) (hh : 0 < h) :
    Chebyshev.psi x - x ≤ h / 2 + (envelope (x + h) + envelope x) / h := by
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hy0 : 0 ≤ x + h := by linarith only [hx, hh]
  have hxy : x ≤ x + h := by linarith only [hh]
  have integrable (a b : ℝ) : IntervalIntegrable (fun t : ℝ => Chebyshev.psi t - t) volume a b :=
    Chebyshev.psi_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable a b)
  have difference : RHPrimeCounting.v1.primitive (x + h) - RHPrimeCounting.v1.primitive x =
      ∫ t in x..(x + h), Chebyshev.psi t - t := by
    rw [primitive_eq_integral hy0, primitive_eq_integral hx0]
    have adjacent := intervalIntegral.integral_add_adjacent_intervals
      (integrable 0 x) (integrable x (x + h))
    linarith only [adjacent]
  have integralLower : (∫ t in x..(x + h), Chebyshev.psi x - t) ≤
      ∫ t in x..(x + h), Chebyshev.psi t - t := by
    apply intervalIntegral.integral_mono_on hxy
      (intervalIntegrable_const.sub (continuous_id.intervalIntegrable x (x + h)))
      (integrable x (x + h))
    intro t ht
    exact sub_le_sub_right (Chebyshev.psi_mono ht.1) t
  have explicit : (∫ t in x..(x + h), Chebyshev.psi x - t) =
      h * (Chebyshev.psi x - x) - h ^ 2 / 2 := by
    have constantInt : IntervalIntegrable (fun _ : ℝ => Chebyshev.psi x) volume x (x + h) :=
      intervalIntegrable_const
    have idInt : IntervalIntegrable (fun t : ℝ => t) volume x (x + h) :=
      continuous_id.intervalIntegrable x (x + h)
    rw [intervalIntegral.integral_sub constantInt idInt]
    simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  rw [explicit, ← difference] at integralLower
  have atX := (abs_le.mp (source rh x hx)).1
  have atY := (abs_le.mp (source rh (x + h) (by linarith only [hx, hh]))).2
  have divided : Chebyshev.psi x - x - h / 2 ≤ (envelope (x + h) + envelope x) / h := by
    apply (le_div_iff₀ hh).mpr
    nlinarith only [integralLower, atX, atY]
  linarith only [divided]

#print axioms actual_psi_upper

/-- The same finite-difference algorithm loses both obsolete v4 constants. -/
theorem psi_budget_strict_gain {x h : ℝ} (hx : 3 ≤ x) (hh : 0 < h) :
    (39702 / 10000 : ℝ) / h <
      (h / 2 + (RHPrimeCounting.v1.primitiveEnvelope (x + h) +
        RHPrimeCounting.v1.primitiveEnvelope x) / h) -
      (h / 2 + (envelope (x + h) + envelope x) / h) := by
  have atX := envelope_strict_gain hx
  have atY := envelope_strict_gain (by linarith only [hx, hh] : 3 ≤ x + h)
  have both : (39702 / 10000 : ℝ) <
      RHPrimeCounting.v1.primitiveEnvelope (x + h) + RHPrimeCounting.v1.primitiveEnvelope x -
        (envelope (x + h) + envelope x) := by linarith only [atX, atY]
  have quotient := div_lt_div_of_pos_right both hh
  have identity :
      (h / 2 + (RHPrimeCounting.v1.primitiveEnvelope (x + h) +
        RHPrimeCounting.v1.primitiveEnvelope x) / h) -
      (h / 2 + (envelope (x + h) + envelope x) / h) =
      (RHPrimeCounting.v1.primitiveEnvelope (x + h) + RHPrimeCounting.v1.primitiveEnvelope x -
        (envelope (x + h) + envelope x)) / h := by ring
  rwa [identity]

#print axioms psi_budget_strict_gain

end RHFrontier.PNT.GMLatest
