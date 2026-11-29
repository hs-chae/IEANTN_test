/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ExplicitNodalMoments
import Mathlib.Data.List.GetD

set_option autoImplicit false
noncomputable section
open Real Set MeasureTheory

namespace RHFrontier.Moments

/-- Exact rational node, with the same zero extension as the analytic spectrum. -/
def qNode (nodes : List ℚ) (j : ℕ) : ℚ := nodes[j]?.getD 0

/-- Integral on one positive mesh cell of `t^k` times its affine interpolation.
The formula follows from the binomial theorem after `t = (j+s)/m`.
It is a rational definition; the analytic correspondence is proved separately. -/
def qCellMoment (k m j : ℕ) (left right : ℚ) : ℚ :=
  (∑ r ∈ Finset.range (k + 1),
    (Nat.choose k r : ℚ) * (j : ℚ) ^ (k - r) *
      (left / (((r + 1 : ℕ) : ℚ) * ((r + 2 : ℕ) : ℚ)) +
        right / ((r + 2 : ℕ) : ℚ))) / (m : ℚ) ^ (k + 1)

/-- Twice the positive-cell moment. For even `k`, this is the full even
spectrum moment when the final node is zero. -/
def qFullMoment (k : ℕ) (nodes : List ℚ) (m : ℕ) : ℚ :=
  2 * ∑ j ∈ Finset.range (nodes.length - 1),
    qCellMoment k m j (qNode nodes j) (qNode nodes (j + 1))

/-- Absolute-node affine envelope. This bounds the moment of the absolute
value; it does not replace the actual signed spectrum. -/
def qAbsoluteMomentUpper (k : ℕ) (nodes : List ℚ) (m : ℕ) : ℚ :=
  qFullMoment k (nodes.map abs) m


open RH080Next.Explicit

def hatMoment (k : ℕ) (j : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (k + 1),
    (Nat.choose k r : ℝ) * j^(k-r) *
      (((-1 : ℝ)^r + 1) / (((r : ℝ)+1) * (r+2)))

theorem shifted_pow_hat_expansion (k : ℕ) (j x : ℝ) :
    (x + j)^k * hat x =
      ∑ r ∈ Finset.range (k + 1),
        (Nat.choose k r : ℝ) * j^(k-r) * (x^r * hat x) := by
  rw [add_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  ring

theorem integrable_shifted_pow_hat (k : ℕ) (j : ℝ) :
    Integrable (fun x : ℝ => (x+j)^k * hat x) := by
  have heq : (fun x : ℝ => (x+j)^k * hat x) =
      (fun x : ℝ => ∑ r ∈ Finset.range (k+1),
        (Nat.choose k r : ℝ) * j^(k-r) * (x^r * hat x)) :=
    funext (shifted_pow_hat_expansion k j)
  rw [heq]
  exact integrable_finsetSum _ (fun r hr =>
    (integrable_pow_mul_hat r).const_mul ((Nat.choose k r : ℝ) * j^(k-r)))

theorem integral_shifted_pow_hat (k : ℕ) (j : ℝ) :
    (∫ x : ℝ, (x+j)^k * hat x) = hatMoment k j := by
  have heq : (fun x : ℝ => (x+j)^k * hat x) =
      (fun x : ℝ => ∑ r ∈ Finset.range (k+1),
        (Nat.choose k r : ℝ) * j^(k-r) * (x^r * hat x)) :=
    funext (shifted_pow_hat_expansion k j)
  rw [heq, integral_finsetSum _ (fun r hr =>
    (integrable_pow_mul_hat r).const_mul ((Nat.choose k r : ℝ) * j^(k-r)))]
  simp_rw [integral_const_mul, integral_pow_mul_hat]
  rfl

theorem integrable_pow_mul_scaled_shifted_hat (k : ℕ) (m j : ℝ) (hm : m ≠ 0) :
    Integrable (fun v : ℝ => v^k * hat (m*v-j)) := by
  have h := (((integrable_shifted_pow_hat k j).comp_sub_right j).comp_mul_left' hm).const_mul (m⁻¹^k)
  convert h using 1
  funext v
  simp only [sub_add_cancel, mul_pow, inv_pow]
  field_simp [hm]

theorem integral_pow_mul_scaled_shifted_hat (k : ℕ) (m j : ℝ) (hm : 0 < m) :
    (∫ v : ℝ, v^k * hat (m*v-j)) = hatMoment k j / m^(k+1) := by
  have hm0 : m ≠ 0 := hm.ne'
  have heq : (fun v : ℝ => v^k * hat (m*v-j)) =
      (fun v : ℝ => m⁻¹^k * (((m*v-j)+j)^k * hat (m*v-j))) := by
    funext v
    simp only [sub_add_cancel, mul_pow, inv_pow]
    field_simp [hm0]
  rw [heq, integral_const_mul,
    Measure.integral_comp_mul_left (fun x : ℝ => ((x-j)+j)^k * hat (x-j)) m,
    integral_sub_right_eq_self (fun x : ℝ => (x+j)^k * hat x), integral_shifted_pow_hat]
  simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr hm), pow_succ, inv_pow]
  field_simp

theorem hatMoment_two (j : ℝ) : hatMoment 2 j = j^2+1/6 := by
  norm_num [hatMoment, Finset.sum_range_succ, Nat.choose]

theorem hatMoment_four (j : ℝ) : hatMoment 4 j = j^4+j^2+1/15 := by
  norm_num [hatMoment, Finset.sum_range_succ, Nat.choose]
  ring

theorem hatMoment_six (j : ℝ) : hatMoment 6 j = j^6+(5/2)*j^4+j^2+1/28 := by
  norm_num [hatMoment, Finset.sum_range_succ, Nat.choose]
  ring



def nodalHatMoment (k : ℕ) (nodes : List ℚ) (m : ℕ) : ℝ :=
  (node nodes 0 * hatMoment k 0 +
    ∑ j ∈ Finset.Ico 1 (nodes.length-1),
      node nodes j * (hatMoment k j + hatMoment k (-(j : ℝ)))) / (m : ℝ)^(k+1)

theorem integrable_pow_mul_affineSpectrum (k : ℕ) (nodes : List ℚ) (m : ℕ) (hm : 0 < m) :
    Integrable (fun v : ℝ => v^k * affineSpectrum nodes m v) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hi0 := integrable_pow_mul_scaled_shifted_hat k (m : ℝ) 0 hm0
  have hip (j : ℕ) : Integrable (fun v : ℝ => v^k * hat ((m : ℝ)*v+j)) := by
    simpa [sub_neg_eq_add] using integrable_pow_mul_scaled_shifted_hat k (m : ℝ) (-(j : ℝ)) hm0
  have hi (j : ℕ) : Integrable (fun v : ℝ => node nodes j *
      (v^k * hat ((m : ℝ)*v-j) + v^k * hat ((m : ℝ)*v+j))) :=
    ((integrable_pow_mul_scaled_shifted_hat k m j hm0).add (hip j)).const_mul _
  have hsum := (hi0.const_mul (node nodes 0)).add
    (integrable_finsetSum (Finset.Ico 1 (nodes.length-1)) (fun j hj => hi j))
  apply hsum.congr
  filter_upwards with v
  simp only [affineSpectrum, Pi.add_apply, sub_zero]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro j hj
    ring

theorem integral_pow_mul_affineSpectrum (k : ℕ) (nodes : List ℚ) (m : ℕ) (hm : 0 < m) :
    (∫ v : ℝ, v^k * affineSpectrum nodes m v) = nodalHatMoment k nodes m := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hi0 : Integrable (fun v : ℝ => v^k * hat ((m : ℝ)*v)) := by
    simpa using integrable_pow_mul_scaled_shifted_hat k m 0 hm'.ne'
  have hip (j : ℕ) : Integrable (fun v : ℝ => v^k * hat ((m : ℝ)*v+j)) := by
    simpa [sub_neg_eq_add] using integrable_pow_mul_scaled_shifted_hat k m (-(j : ℝ)) hm'.ne'
  have hi (j : ℕ) : Integrable (fun v : ℝ => node nodes j *
      (v^k * hat ((m : ℝ)*v-j) + v^k * hat ((m : ℝ)*v+j))) :=
    ((integrable_pow_mul_scaled_shifted_hat k m j hm'.ne').add (hip j)).const_mul _
  have heq : (fun v : ℝ => v^k * affineSpectrum nodes m v) = (fun v : ℝ =>
      node nodes 0 * (v^k * hat ((m : ℝ)*v)) +
        ∑ j ∈ Finset.Ico 1 (nodes.length-1),
          node nodes j * (v^k * hat ((m : ℝ)*v-j) + v^k * hat ((m : ℝ)*v+j))) := by
    funext v
    simp only [affineSpectrum, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro j hj
      ring
  have hpair (j : ℕ) : (∫ v : ℝ, node nodes j *
      (v^k * hat ((m : ℝ)*v-j) + v^k * hat ((m : ℝ)*v+j))) =
      node nodes j * (hatMoment k j + hatMoment k (-(j : ℝ))) / (m : ℝ)^(k+1) := by
    rw [integral_const_mul, integral_add
      (integrable_pow_mul_scaled_shifted_hat k m j hm'.ne') (hip j),
      integral_pow_mul_scaled_shifted_hat k m j hm',
      show (∫ v : ℝ, v^k * hat ((m : ℝ)*v+j)) =
        hatMoment k (-(j : ℝ)) / (m : ℝ)^(k+1) by
        simpa [sub_neg_eq_add] using integral_pow_mul_scaled_shifted_hat k m (-(j : ℝ)) hm']
    ring
  rw [heq, integral_add (hi0.const_mul _) (integrable_finsetSum _ (fun j hj => hi j)),
    integral_const_mul, integral_finsetSum _ (fun j hj => hi j)]
  simp_rw [hpair]
  rw [show (∫ v : ℝ, v^k * hat ((m : ℝ)*v)) = hatMoment k 0 / (m : ℝ)^(k+1) by
    simpa using integral_pow_mul_scaled_shifted_hat k m 0 hm']
  unfold nodalHatMoment
  rw [← Finset.sum_div]
  ring


theorem qCellMoment_two (m j : ℕ) (left right : ℚ) (hm : 0 < m) :
    qCellMoment 2 m j left right =
      ((6*(j:ℚ)^2+4*j+1)*left + (6*(j:ℚ)^2+8*j+3)*right) / (12*(m:ℚ)^3) := by
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  norm_num [qCellMoment, Finset.sum_range_succ, Nat.choose]
  field_simp [hm0]
  ring

theorem collect_cell_two (a : ℕ → ℚ) (N : ℕ) :
    (∑ j ∈ Finset.range (N+1), ((6*(j:ℚ)^2+4*j+1)*a j + (6*(j:ℚ)^2+8*j+3)*a (j+1))) =
      a 0 + (∑ j ∈ Finset.Ico 1 (N+1), (12*(j:ℚ)^2+2)*a j) +
        (6*(N:ℚ)^2+8*N+3)*a (N+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Ico_succ_top (by omega : 1 ≤ N+1)]
    push_cast
    ring

theorem qFullMoment_two_eq (nodes : List ℚ) (m : ℕ)
    (hlen : 2 ≤ nodes.length) (hm : 0 < m)
    (hlast : qNode nodes (nodes.length-1) = 0) :
    qFullMoment 2 nodes m =
      (qNode nodes 0 / 6 + 2*(∑ j ∈ Finset.Ico 1 (nodes.length-1),
        qNode nodes j * ((j:ℚ)^2+1/6))) / (m:ℚ)^3 := by
  have hN : nodes.length-1 = (nodes.length-2)+1 := by omega
  have hc := collect_cell_two (qNode nodes) (nodes.length-2)
  rw [← hN, hlast, mul_zero, add_zero] at hc
  unfold qFullMoment
  simp_rw [qCellMoment_two _ _ _ _ hm]
  rw [← Finset.sum_div, hc]
  have hs : (∑ j ∈ Finset.Ico 1 (nodes.length-1), (12*(j:ℚ)^2+2)*qNode nodes j) =
      12 * (∑ j ∈ Finset.Ico 1 (nodes.length-1), qNode nodes j * ((j:ℚ)^2+1/6)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hs]
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp [hm0]
  ring

theorem qCellMoment_four (m j : ℕ) (left right : ℚ) (hm : 0 < m) :
    qCellMoment 4 m j left right =
      ((15*(j:ℚ)^4+20*j^3+15*j^2+6*j+1)*left + (15*(j:ℚ)^4+40*j^3+45*j^2+24*j+5)*right) / (30*(m:ℚ)^5) := by
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  norm_num [qCellMoment, Finset.sum_range_succ, Nat.choose]
  field_simp [hm0]
  ring

theorem collect_cell_four (a : ℕ → ℚ) (N : ℕ) :
    (∑ j ∈ Finset.range (N+1), ((15*(j:ℚ)^4+20*j^3+15*j^2+6*j+1)*a j + (15*(j:ℚ)^4+40*j^3+45*j^2+24*j+5)*a (j+1))) =
      a 0 + (∑ j ∈ Finset.Ico 1 (N+1), (30*(j:ℚ)^4+30*j^2+2)*a j) +
        (15*(N:ℚ)^4+40*N^3+45*N^2+24*N+5)*a (N+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Ico_succ_top (by omega : 1 ≤ N+1)]
    push_cast
    ring

theorem qFullMoment_four_eq (nodes : List ℚ) (m : ℕ)
    (hlen : 2 ≤ nodes.length) (hm : 0 < m)
    (hlast : qNode nodes (nodes.length-1) = 0) :
    qFullMoment 4 nodes m =
      (qNode nodes 0 / 15 + 2*(∑ j ∈ Finset.Ico 1 (nodes.length-1),
        qNode nodes j * ((j:ℚ)^4+j^2+1/15))) / (m:ℚ)^5 := by
  have hN : nodes.length-1 = (nodes.length-2)+1 := by omega
  have hc := collect_cell_four (qNode nodes) (nodes.length-2)
  rw [← hN, hlast, mul_zero, add_zero] at hc
  unfold qFullMoment
  simp_rw [qCellMoment_four _ _ _ _ hm]
  rw [← Finset.sum_div, hc]
  have hs : (∑ j ∈ Finset.Ico 1 (nodes.length-1), (30*(j:ℚ)^4+30*j^2+2)*qNode nodes j) =
      30 * (∑ j ∈ Finset.Ico 1 (nodes.length-1), qNode nodes j * ((j:ℚ)^4+j^2+1/15)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hs]
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp [hm0]
  ring

theorem qCellMoment_six (m j : ℕ) (left right : ℚ) (hm : 0 < m) :
    qCellMoment 6 m j left right =
      ((28*(j:ℚ)^6+56*j^5+70*j^4+56*j^3+28*j^2+8*j+1)*left + (28*(j:ℚ)^6+112*j^5+210*j^4+224*j^3+140*j^2+48*j+7)*right) / (56*(m:ℚ)^7) := by
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  norm_num [qCellMoment, Finset.sum_range_succ, Nat.choose]
  field_simp [hm0]
  ring

theorem collect_cell_six (a : ℕ → ℚ) (N : ℕ) :
    (∑ j ∈ Finset.range (N+1), ((28*(j:ℚ)^6+56*j^5+70*j^4+56*j^3+28*j^2+8*j+1)*a j + (28*(j:ℚ)^6+112*j^5+210*j^4+224*j^3+140*j^2+48*j+7)*a (j+1))) =
      a 0 + (∑ j ∈ Finset.Ico 1 (N+1), (56*(j:ℚ)^6+140*j^4+56*j^2+2)*a j) +
        (28*(N:ℚ)^6+112*N^5+210*N^4+224*N^3+140*N^2+48*N+7)*a (N+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Ico_succ_top (by omega : 1 ≤ N+1)]
    push_cast
    ring

theorem qFullMoment_six_eq (nodes : List ℚ) (m : ℕ)
    (hlen : 2 ≤ nodes.length) (hm : 0 < m)
    (hlast : qNode nodes (nodes.length-1) = 0) :
    qFullMoment 6 nodes m =
      (qNode nodes 0 / 28 + 2*(∑ j ∈ Finset.Ico 1 (nodes.length-1),
        qNode nodes j * ((j:ℚ)^6+(5/2)*j^4+j^2+1/28))) / (m:ℚ)^7 := by
  have hN : nodes.length-1 = (nodes.length-2)+1 := by omega
  have hc := collect_cell_six (qNode nodes) (nodes.length-2)
  rw [← hN, hlast, mul_zero, add_zero] at hc
  unfold qFullMoment
  simp_rw [qCellMoment_six _ _ _ _ hm]
  rw [← Finset.sum_div, hc]
  have hs : (∑ j ∈ Finset.Ico 1 (nodes.length-1), (56*(j:ℚ)^6+140*j^4+56*j^2+2)*qNode nodes j) =
      56 * (∑ j ∈ Finset.Ico 1 (nodes.length-1), qNode nodes j * ((j:ℚ)^6+(5/2)*j^4+j^2+1/28)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hs]
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp [hm0]
  ring



theorem cast_qNode (nodes : List ℚ) (j : ℕ) :
    ((qNode nodes j : ℚ) : ℝ) = node nodes j := by
  simp [qNode, node, List.getD_eq_getElem?_getD]

theorem node_map_abs (nodes : List ℚ) (j : ℕ) :
    node (nodes.map abs) j = |node nodes j| := by
  unfold node
  have h := List.getD_map (l := nodes) (d := (0 : ℚ)) abs (n := j)
  simpa only [abs_zero, Rat.cast_abs] using congrArg (fun x : ℚ => (x : ℝ)) h

theorem integral_sq_affineSpectrum_eq_qFullMoment (nodes : List ℚ) (m : ℕ)
    (hlen : 2 ≤ nodes.length) (hm : 0 < m)
    (hlast : node nodes (nodes.length-1) = 0) :
    (∫ v : ℝ, v^2 * affineSpectrum nodes m v) = (qFullMoment 2 nodes m : ℝ) := by
  have hqReal : ((qNode nodes (nodes.length-1) : ℚ) : ℝ) = 0 :=
    (cast_qNode nodes _).trans hlast
  have hq : qNode nodes (nodes.length-1) = 0 := by exact_mod_cast hqReal
  rw [integral_pow_mul_affineSpectrum 2 nodes m hm, qFullMoment_two_eq nodes m hlen hm hq]
  push_cast
  simp_rw [cast_qNode]
  simp only [nodalHatMoment, hatMoment_two]
  have hs : (∑ j ∈ Finset.Ico 1 (nodes.length-1),
      node nodes j * (((j:ℝ)^2+1/6) + ((-(j:ℝ))^2+1/6))) =
      2*(∑ j ∈ Finset.Ico 1 (nodes.length-1), node nodes j * ((j:ℝ)^2+1/6)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hs]
  ring

theorem integral_four_affineSpectrum_eq_qFullMoment (nodes : List ℚ) (m : ℕ)
    (hlen : 2 ≤ nodes.length) (hm : 0 < m)
    (hlast : node nodes (nodes.length-1) = 0) :
    (∫ v : ℝ, v^4 * affineSpectrum nodes m v) = (qFullMoment 4 nodes m : ℝ) := by
  have hqReal : ((qNode nodes (nodes.length-1) : ℚ) : ℝ) = 0 :=
    (cast_qNode nodes _).trans hlast
  have hq : qNode nodes (nodes.length-1) = 0 := by exact_mod_cast hqReal
  rw [integral_pow_mul_affineSpectrum 4 nodes m hm, qFullMoment_four_eq nodes m hlen hm hq]
  push_cast
  simp_rw [cast_qNode]
  simp only [nodalHatMoment, hatMoment_four]
  have hs : (∑ j ∈ Finset.Ico 1 (nodes.length-1),
      node nodes j * (((j:ℝ)^4+(j:ℝ)^2+1/15) + ((-(j:ℝ))^4+(-(j:ℝ))^2+1/15))) =
      2*(∑ j ∈ Finset.Ico 1 (nodes.length-1), node nodes j * ((j:ℝ)^4+(j:ℝ)^2+1/15)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hs]
  ring

theorem integral_six_affineSpectrum_eq_qFullMoment (nodes : List ℚ) (m : ℕ)
    (hlen : 2 ≤ nodes.length) (hm : 0 < m)
    (hlast : node nodes (nodes.length-1) = 0) :
    (∫ v : ℝ, v^6 * affineSpectrum nodes m v) = (qFullMoment 6 nodes m : ℝ) := by
  have hqReal : ((qNode nodes (nodes.length-1) : ℚ) : ℝ) = 0 :=
    (cast_qNode nodes _).trans hlast
  have hq : qNode nodes (nodes.length-1) = 0 := by exact_mod_cast hqReal
  rw [integral_pow_mul_affineSpectrum 6 nodes m hm, qFullMoment_six_eq nodes m hlen hm hq]
  push_cast
  simp_rw [cast_qNode]
  simp only [nodalHatMoment, hatMoment_six]
  have hs : (∑ j ∈ Finset.Ico 1 (nodes.length-1),
      node nodes j * (((j:ℝ)^6+(5/2)*(j:ℝ)^4+(j:ℝ)^2+1/28) + ((-(j:ℝ))^6+(5/2)*(-(j:ℝ))^4+(-(j:ℝ))^2+1/28))) =
      2*(∑ j ∈ Finset.Ico 1 (nodes.length-1), node nodes j * ((j:ℝ)^6+(5/2)*(j:ℝ)^4+(j:ℝ)^2+1/28)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hs]
  ring

theorem absoluteSpectrum_eq_affine_map_abs (nodes : List ℚ) (m : ℕ) :
    absoluteSpectrum nodes m = affineSpectrum (nodes.map abs) m := by
  funext v
  simp only [absoluteSpectrum, affineSpectrum, List.length_map, node_map_abs]

theorem integrable_pow_mul_absoluteSpectrum (k : ℕ) (nodes : List ℚ) (m : ℕ)
    (hm : 0 < m) :
    Integrable (fun v : ℝ => v^k * absoluteSpectrum nodes m v) := by
  rw [absoluteSpectrum_eq_affine_map_abs]
  exact integrable_pow_mul_affineSpectrum k (nodes.map abs) m hm

theorem integrable_six_abs_affineSpectrum (nodes : List ℚ) (m : ℕ) (hm : 0 < m) :
    Integrable (fun v : ℝ => v^6 * |affineSpectrum nodes m v|) := by
  apply (integrable_pow_mul_absoluteSpectrum 6 nodes m hm).mono'
  · exact ((continuous_id.pow 6).mul (continuous_affineSpectrum nodes m).abs).aestronglyMeasurable
  · filter_upwards with v
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_left (abs_affineSpectrum_le_absoluteSpectrum nodes m v) (by positivity)

theorem integral_six_abs_affineSpectrum_le_qAbsoluteMomentUpper (nodes : List ℚ) (m : ℕ)
    (hlen : 2 ≤ nodes.length) (hm : 0 < m)
    (hlast : node nodes (nodes.length-1) = 0) :
    (∫ v : ℝ, v^6 * |affineSpectrum nodes m v|) ≤
      (qAbsoluteMomentUpper 6 nodes m : ℝ) := by
  have hlen' : 2 ≤ (nodes.map abs).length := by simpa using hlen
  have hlast' : node (nodes.map abs) ((nodes.map abs).length-1) = 0 := by
    simp only [List.length_map, node_map_abs, hlast, abs_zero]
  calc
    (∫ v : ℝ, v^6 * |affineSpectrum nodes m v|) ≤
        ∫ v : ℝ, v^6 * absoluteSpectrum nodes m v :=
      integral_mono (integrable_six_abs_affineSpectrum nodes m hm)
        (integrable_pow_mul_absoluteSpectrum 6 nodes m hm)
        (fun v => mul_le_mul_of_nonneg_left
          (abs_affineSpectrum_le_absoluteSpectrum nodes m v) (by positivity))
    _ = (qAbsoluteMomentUpper 6 nodes m : ℝ) := by
      rw [absoluteSpectrum_eq_affine_map_abs]
      exact integral_six_affineSpectrum_eq_qFullMoment (nodes.map abs) m hlen' hm hlast'

#print axioms integrable_pow_mul_affineSpectrum
#print axioms integral_sq_affineSpectrum_eq_qFullMoment
#print axioms integral_four_affineSpectrum_eq_qFullMoment
#print axioms integrable_six_abs_affineSpectrum
#print axioms integral_six_abs_affineSpectrum_le_qAbsoluteMomentUpper
end RHFrontier.Moments
