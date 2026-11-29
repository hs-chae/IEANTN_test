/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import PopulationForestFinal
import PopulationAffineFacts
import FapFFTNorm
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
noncomputable section
open scoped BigOperators Interval
open Real MeasureTheory
namespace RHFrontier.Population.FFTMath
open RH080Next.FFT RH080Next.FFT.IntegerModel RH080Next.Explicit
open RH080Next.Primal RH080Next.Primal.FapFFTKernel

abbrev coefficient (j : Nat) : Int := PopulationForest17.coefficient j
abbrev input (n j : Nat) : CInt := PopulationForest17.input n j

def realCoefficient (j : Nat) : ℝ := (coefficient j : ℝ) / 10000000000000000

private theorem direct_sum (d j : Nat) (a : Nat → ℂ) :
    (∑k ∈ Finset.range d, if j=k then a k else 0) = if j<d then a j else 0 := by
  by_cases hj : j<d
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp
    · intro k hk different
      simp [Ne.symm different]
    · intro absent
      exact False.elim (absent (Finset.mem_range.mpr hj))
  · rw [ite_eq_right hj]
    apply Finset.sum_eq_zero
    intro k hk
    have hne : j≠k := by intro he; subst j; exact hj (Finset.mem_range.mp hk)
    simp [hne]

private theorem mirror_sum (n d j : Nat) (hn : d≤n) (hj : j<n) (a : Nat → ℂ) :
    (∑k ∈ Finset.range d, if j=n-k then a k else 0) = if n-j<d then a (n-j) else 0 := by
  by_cases hs : n-j<d
  · rw [ite_eq_left hs, Finset.sum_eq_single (n-j)]
    · rw [ite_eq_left (show j=n-(n-j) by omega)]
    · intro k hk different
      have hne : j≠n-k := by have hk' := Finset.mem_range.mp hk; omega
      simp [hne]
    · intro absent
      exact False.elim (absent (Finset.mem_range.mpr hs))
  · rw [ite_eq_right hs]
    apply Finset.sum_eq_zero
    intro k hk
    have hne : j≠n-k := by have hk' := Finset.mem_range.mp hk; omega
    simp [hne]

theorem decode_input_eq_symmetric (n : Nat) (hn : 800≤n) (j : Nat) (hj : j<n) :
    decode (input n j) = symmetricInput n 400 (fun k => (realCoefficient k : ℂ)) j := by
  unfold symmetricInput
  rw [Finset.sum_add_distrib, direct_sum, mirror_sum n 400 j (by omega) hj]
  by_cases hl : j<400
  · have hr : ¬n-j<400 := by omega
    simp only [hl, hr, ite_true, ite_false, add_zero, input, PopulationForest17.input]
    apply Complex.ext <;> simp [decode, realCoefficient, unit] <;> ring
  · by_cases hr : n-j<400
    · simp only [hl, hr, ite_true, ite_false, zero_add, input, PopulationForest17.input]
      apply Complex.ext <;> simp [decode, realCoefficient, unit] <;> ring
    · simp [hl, hr, input, PopulationForest17.input, decode_zero]

def massNumerator : Nat := 2 * ∑ j ∈ Finset.range 400, (coefficient j).natAbs

theorem massNumerator_bound : massNumerator ≤ 1500000000000000000 := by
  decide +kernel

theorem input_mass_le (n : Nat) (hn : 800≤n) :
    coefficientMass n (fun j => decode (input n j)) ≤ 150 := by
  have heq : coefficientMass n (fun j => decode (input n j)) =
      coefficientMass n (symmetricInput n 400 (fun k => (realCoefficient k : ℂ))) := by
    unfold coefficientMass
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only
    rw [decode_input_eq_symmetric n hn j (Finset.mem_range.mp hj)]
  rw [heq]
  apply (symmetric_mass_le n 400 _).trans
  have hs : (2:ℝ)*(∑j ∈ Finset.range 400, ‖(realCoefficient j : ℂ)‖) =
      (massNumerator:ℝ)/10000000000000000 := by
    simp only [Complex.norm_real, Real.norm_eq_abs, realCoefficient, abs_div,
      abs_of_pos (by norm_num : (0:ℝ)<10000000000000000)]
    unfold massNumerator
    push_cast
    simp only [← natAbs_cast]
    rw [← Finset.sum_div]
    ring
  rw [hs]
  have hb : (massNumerator:ℝ) ≤ 1500000000000000000 := by exact_mod_cast massNumerator_bound
  linarith

theorem actual_dft_re (n k : Nat) (hn : 800≤n) :
    (dftSum n k (negativeRoot n) (fun j => decode (input n j))).re =
      cosineSeries 400 realCoefficient ((k:ℝ)/n) := by
  have he : dftSum n k (negativeRoot n) (fun j => decode (input n j)) =
      dftSum n k (negativeRoot n) (symmetricInput n 400 (fun j => (realCoefficient j:ℂ))) := by
    unfold dftSum
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only
    rw [decode_input_eq_symmetric n hn j (Finset.mem_range.mp hj)]
  rw [he]
  exact dft_symmetric_re n 400 k (by omega) (by omega) realCoefficient

theorem affineNodes_eq_map : Data.affineNodes = (List.range 401).map Data.rationalNode := by
  have hz : Data.rationalNode 400 = 0 := by
    unfold Data.rationalNode Data.integerNode Data.encodedNode
    rw [List.getElem?_eq_none (by rw [encoded_length])]
    simp
  have hr : List.range 401 = List.range 400 ++ [400] := List.range_succ
  change (List.range 400).map Data.rationalNode ++ [0] = (List.range 401).map Data.rationalNode
  rw [hr, List.map_append]
  simp only [List.map_singleton, hz]

lemma coefficient_eq_integerNode (j : Nat) : coefficient j = Data.integerNode j := rfl

lemma actual_node_eq_coefficient (j : Nat) (hj : j<400) :
    node Data.affineNodes j = realCoefficient j := by
  have hs : Data.affineNodes[j]? = some (Data.rationalNode j) := by
    rw [affineNodes_eq_map]
    simp [show j<401 by omega]
  unfold node
  rw [List.getD_eq_getElem?_getD, hs]
  simp only [Option.getD_some]
  rw [realCoefficient, coefficient_eq_integerNode]
  simp [Data.rationalNode, Data.scale]

theorem nodalPolynomial_eq_series (y : ℝ) :
    nodalPolynomial Data.affineNodes y = cosineSeries 400 realCoefficient y := by
  unfold cosineSeries
  rw [Finset.sum_range_eq_add_Ico _ (by decide : 0<400)]
  unfold nodalPolynomial
  rw [affineNodes_length]
  norm_num only [Nat.reduceSub]
  rw [actual_node_eq_coefficient 0 (by decide)]
  simp only [seriesWeight, frequency, Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one, one_mul, ite_true]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hJ := Finset.mem_Ico.mp hj
  rw [actual_node_eq_coefficient j hJ.2]
  simp only [ite_eq_right (show j≠0 by omega)]
  ring

theorem series_period : cosineSeries 400 realCoefficient 1 = cosineSeries 400 realCoefficient 0 := by
  unfold cosineSeries
  apply Finset.sum_congr rfl
  intro j hj
  have hp : Real.cos (frequency j) = 1 := by
    convert Real.cos_nat_mul_two_pi j using 1 <;> unfold frequency <;> congr 1 <;> ring
  simp [hp]

def quadNumerator : Nat := ∑ j ∈ Finset.range 400, 20 * j * j * (coefficient j).natAbs

theorem curvature_bound :
    (∑j ∈ Finset.range 400, |seriesWeight realCoefficient j| *(frequency j)^2) ≤
      4*(quadNumerator:ℝ)/10000000000000000 := by
  have he : 4*(quadNumerator:ℝ)/10000000000000000 =
      ∑j ∈ Finset.range 400, 80*(j:ℝ)^2*((coefficient j).natAbs:ℝ)/10000000000000000 := by
    unfold quadNumerator
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he]
  apply Finset.sum_le_sum
  intro j hj
  have hp : Real.pi^2 ≤ 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d20]
  have hf : (frequency j)^2 ≤ 40*(j:ℝ)^2 := by
    unfold frequency
    nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg (j:ℝ))]
  have hw : |seriesWeight realCoefficient j| ≤ 2*|realCoefficient j| := by
    by_cases hz : j=0
    · subst j
      simp only [seriesWeight, ite_true, one_mul]
      linarith [abs_nonneg (realCoefficient 0)]
    · simp [seriesWeight, hz, abs_mul]
  calc
    _ ≤ (2*|realCoefficient j|)*(40*(j:ℝ)^2) :=
      mul_le_mul hw hf (sq_nonneg _) (by positivity)
    _ = _ := by
      rw [realCoefficient, abs_div, abs_of_pos (by norm_num : (0:ℝ)<10000000000000000), ← natAbs_cast]
      ring

theorem periodic_integral_bound (G : Nat) (hG : 0<G) :
    (∫ y in (0:ℝ)..1, |nodalPolynomial Data.affineNodes y|) ≤
      (∑k ∈ Finset.range G, |cosineSeries 400 realCoefficient ((k:ℝ)/G)|)/(G:ℝ) +
        (quadNumerator:ℝ)/(3*10000000000000000*(G:ℝ)^2) := by
  simp_rw [nodalPolynomial_eq_series]
  have h := cosine_series_abs_chord_quadrature 400 (seriesWeight realCoefficient) frequency G hG series_period
  change (∫ y in (0:ℝ)..1, |cosineSeries 400 realCoefficient y|) ≤ _ at h
  have hc := div_le_div_of_nonneg_right curvature_bound (by positivity : (0:ℝ)≤12*(G:ℝ)^2)
  apply h.trans
  apply add_le_add le_rfl
  convert hc using 1 <;> ring

open PopulationForest17 in
theorem top_table_shape : w17 = (unit,0) :: w17.tail := by rfl

open PopulationForest17 in
theorem top_table_length : w17.length = 65536 := by decide +kernel

open PopulationForest17 in
theorem seed_exact : decode seed = rootSeed17 := by
  apply Complex.ext <;> norm_num [seed, decode, unit, rootSeed17]


open PopulationForest17 in
theorem all_stage_chains : ∀ t<17,
    DecimationTrace (17-(t+1)) w17 (stages (t+1)) := by
  intro t ht
  interval_cases t
  · exact (DecimationTrace.cons 15 w17 w16 w01 decimation16 (DecimationTrace.cons 14 w16 w15 w01 decimation15 (DecimationTrace.cons 13 w15 w14 w01 decimation14 (DecimationTrace.cons 12 w14 w13 w01 decimation13 (DecimationTrace.cons 11 w13 w12 w01 decimation12 (DecimationTrace.cons 10 w12 w11 w01 decimation11 (DecimationTrace.cons 9 w11 w10 w01 decimation10 (DecimationTrace.cons 8 w10 w09 w01 decimation09 (DecimationTrace.cons 7 w09 w08 w01 decimation08 (DecimationTrace.cons 6 w08 w07 w01 decimation07 (DecimationTrace.cons 5 w07 w06 w01 decimation06 (DecimationTrace.cons 4 w06 w05 w01 decimation05 (DecimationTrace.cons 3 w05 w04 w01 decimation04 (DecimationTrace.cons 2 w04 w03 w01 decimation03 (DecimationTrace.cons 1 w03 w02 w01 decimation02 (DecimationTrace.cons 0 w02 w01 w01 decimation01 (DecimationTrace.refl w01)))))))))))))))))
  · exact (DecimationTrace.cons 14 w17 w16 w02 decimation16 (DecimationTrace.cons 13 w16 w15 w02 decimation15 (DecimationTrace.cons 12 w15 w14 w02 decimation14 (DecimationTrace.cons 11 w14 w13 w02 decimation13 (DecimationTrace.cons 10 w13 w12 w02 decimation12 (DecimationTrace.cons 9 w12 w11 w02 decimation11 (DecimationTrace.cons 8 w11 w10 w02 decimation10 (DecimationTrace.cons 7 w10 w09 w02 decimation09 (DecimationTrace.cons 6 w09 w08 w02 decimation08 (DecimationTrace.cons 5 w08 w07 w02 decimation07 (DecimationTrace.cons 4 w07 w06 w02 decimation06 (DecimationTrace.cons 3 w06 w05 w02 decimation05 (DecimationTrace.cons 2 w05 w04 w02 decimation04 (DecimationTrace.cons 1 w04 w03 w02 decimation03 (DecimationTrace.cons 0 w03 w02 w02 decimation02 (DecimationTrace.refl w02))))))))))))))))
  · exact (DecimationTrace.cons 13 w17 w16 w03 decimation16 (DecimationTrace.cons 12 w16 w15 w03 decimation15 (DecimationTrace.cons 11 w15 w14 w03 decimation14 (DecimationTrace.cons 10 w14 w13 w03 decimation13 (DecimationTrace.cons 9 w13 w12 w03 decimation12 (DecimationTrace.cons 8 w12 w11 w03 decimation11 (DecimationTrace.cons 7 w11 w10 w03 decimation10 (DecimationTrace.cons 6 w10 w09 w03 decimation09 (DecimationTrace.cons 5 w09 w08 w03 decimation08 (DecimationTrace.cons 4 w08 w07 w03 decimation07 (DecimationTrace.cons 3 w07 w06 w03 decimation06 (DecimationTrace.cons 2 w06 w05 w03 decimation05 (DecimationTrace.cons 1 w05 w04 w03 decimation04 (DecimationTrace.cons 0 w04 w03 w03 decimation03 (DecimationTrace.refl w03)))))))))))))))
  · exact (DecimationTrace.cons 12 w17 w16 w04 decimation16 (DecimationTrace.cons 11 w16 w15 w04 decimation15 (DecimationTrace.cons 10 w15 w14 w04 decimation14 (DecimationTrace.cons 9 w14 w13 w04 decimation13 (DecimationTrace.cons 8 w13 w12 w04 decimation12 (DecimationTrace.cons 7 w12 w11 w04 decimation11 (DecimationTrace.cons 6 w11 w10 w04 decimation10 (DecimationTrace.cons 5 w10 w09 w04 decimation09 (DecimationTrace.cons 4 w09 w08 w04 decimation08 (DecimationTrace.cons 3 w08 w07 w04 decimation07 (DecimationTrace.cons 2 w07 w06 w04 decimation06 (DecimationTrace.cons 1 w06 w05 w04 decimation05 (DecimationTrace.cons 0 w05 w04 w04 decimation04 (DecimationTrace.refl w04))))))))))))))
  · exact (DecimationTrace.cons 11 w17 w16 w05 decimation16 (DecimationTrace.cons 10 w16 w15 w05 decimation15 (DecimationTrace.cons 9 w15 w14 w05 decimation14 (DecimationTrace.cons 8 w14 w13 w05 decimation13 (DecimationTrace.cons 7 w13 w12 w05 decimation12 (DecimationTrace.cons 6 w12 w11 w05 decimation11 (DecimationTrace.cons 5 w11 w10 w05 decimation10 (DecimationTrace.cons 4 w10 w09 w05 decimation09 (DecimationTrace.cons 3 w09 w08 w05 decimation08 (DecimationTrace.cons 2 w08 w07 w05 decimation07 (DecimationTrace.cons 1 w07 w06 w05 decimation06 (DecimationTrace.cons 0 w06 w05 w05 decimation05 (DecimationTrace.refl w05)))))))))))))
  · exact (DecimationTrace.cons 10 w17 w16 w06 decimation16 (DecimationTrace.cons 9 w16 w15 w06 decimation15 (DecimationTrace.cons 8 w15 w14 w06 decimation14 (DecimationTrace.cons 7 w14 w13 w06 decimation13 (DecimationTrace.cons 6 w13 w12 w06 decimation12 (DecimationTrace.cons 5 w12 w11 w06 decimation11 (DecimationTrace.cons 4 w11 w10 w06 decimation10 (DecimationTrace.cons 3 w10 w09 w06 decimation09 (DecimationTrace.cons 2 w09 w08 w06 decimation08 (DecimationTrace.cons 1 w08 w07 w06 decimation07 (DecimationTrace.cons 0 w07 w06 w06 decimation06 (DecimationTrace.refl w06))))))))))))
  · exact (DecimationTrace.cons 9 w17 w16 w07 decimation16 (DecimationTrace.cons 8 w16 w15 w07 decimation15 (DecimationTrace.cons 7 w15 w14 w07 decimation14 (DecimationTrace.cons 6 w14 w13 w07 decimation13 (DecimationTrace.cons 5 w13 w12 w07 decimation12 (DecimationTrace.cons 4 w12 w11 w07 decimation11 (DecimationTrace.cons 3 w11 w10 w07 decimation10 (DecimationTrace.cons 2 w10 w09 w07 decimation09 (DecimationTrace.cons 1 w09 w08 w07 decimation08 (DecimationTrace.cons 0 w08 w07 w07 decimation07 (DecimationTrace.refl w07)))))))))))
  · exact (DecimationTrace.cons 8 w17 w16 w08 decimation16 (DecimationTrace.cons 7 w16 w15 w08 decimation15 (DecimationTrace.cons 6 w15 w14 w08 decimation14 (DecimationTrace.cons 5 w14 w13 w08 decimation13 (DecimationTrace.cons 4 w13 w12 w08 decimation12 (DecimationTrace.cons 3 w12 w11 w08 decimation11 (DecimationTrace.cons 2 w11 w10 w08 decimation10 (DecimationTrace.cons 1 w10 w09 w08 decimation09 (DecimationTrace.cons 0 w09 w08 w08 decimation08 (DecimationTrace.refl w08))))))))))
  · exact (DecimationTrace.cons 7 w17 w16 w09 decimation16 (DecimationTrace.cons 6 w16 w15 w09 decimation15 (DecimationTrace.cons 5 w15 w14 w09 decimation14 (DecimationTrace.cons 4 w14 w13 w09 decimation13 (DecimationTrace.cons 3 w13 w12 w09 decimation12 (DecimationTrace.cons 2 w12 w11 w09 decimation11 (DecimationTrace.cons 1 w11 w10 w09 decimation10 (DecimationTrace.cons 0 w10 w09 w09 decimation09 (DecimationTrace.refl w09)))))))))
  · exact (DecimationTrace.cons 6 w17 w16 w10 decimation16 (DecimationTrace.cons 5 w16 w15 w10 decimation15 (DecimationTrace.cons 4 w15 w14 w10 decimation14 (DecimationTrace.cons 3 w14 w13 w10 decimation13 (DecimationTrace.cons 2 w13 w12 w10 decimation12 (DecimationTrace.cons 1 w12 w11 w10 decimation11 (DecimationTrace.cons 0 w11 w10 w10 decimation10 (DecimationTrace.refl w10))))))))
  · exact (DecimationTrace.cons 5 w17 w16 w11 decimation16 (DecimationTrace.cons 4 w16 w15 w11 decimation15 (DecimationTrace.cons 3 w15 w14 w11 decimation14 (DecimationTrace.cons 2 w14 w13 w11 decimation13 (DecimationTrace.cons 1 w13 w12 w11 decimation12 (DecimationTrace.cons 0 w12 w11 w11 decimation11 (DecimationTrace.refl w11)))))))
  · exact (DecimationTrace.cons 4 w17 w16 w12 decimation16 (DecimationTrace.cons 3 w16 w15 w12 decimation15 (DecimationTrace.cons 2 w15 w14 w12 decimation14 (DecimationTrace.cons 1 w14 w13 w12 decimation13 (DecimationTrace.cons 0 w13 w12 w12 decimation12 (DecimationTrace.refl w12))))))
  · exact (DecimationTrace.cons 3 w17 w16 w13 decimation16 (DecimationTrace.cons 2 w16 w15 w13 decimation15 (DecimationTrace.cons 1 w15 w14 w13 decimation14 (DecimationTrace.cons 0 w14 w13 w13 decimation13 (DecimationTrace.refl w13)))))
  · exact (DecimationTrace.cons 2 w17 w16 w14 decimation16 (DecimationTrace.cons 1 w16 w15 w14 decimation15 (DecimationTrace.cons 0 w15 w14 w14 decimation14 (DecimationTrace.refl w14))))
  · exact (DecimationTrace.cons 1 w17 w16 w15 decimation16 (DecimationTrace.cons 0 w16 w15 w15 decimation15 (DecimationTrace.refl w15)))
  · exact (DecimationTrace.cons 0 w17 w16 w16 decimation16 (DecimationTrace.refl w16))
  · exact (DecimationTrace.refl w17)

theorem sample_error (k : Nat) (hk : k < 131072) :
    ‖decode (PopulationForest17.output.getD k (0,0)) -
      dftSum 131072 k (negativeRoot 131072)
        (fun j => decode (input 131072 j))‖ ≤ (1 / 10000000000000000 : ℝ) := by
  apply PopulationForest17.complete_execution.dft_error_of_mass
    (1 / 100000000000000000000) 150 (1 / 10000000000000000) (by norm_num)
  · apply stage17_bounds PopulationForest17.seed PopulationForest17.w17.tail PopulationForest17.stages
    · rw [← top_table_shape]; exact top_table_length
    · exact seed_exact
    · exact PopulationForest17.global_twiddle_trace
    · intro t ht
      rw [← top_table_shape]
      exact all_stage_chains t ht
  · exact input_mass_le 131072 (by norm_num)
  · norm_num [unit]
  · exact hk


theorem actual_sample_abs (k : Nat) (hk : k<131072) :
    |cosineSeries 400 realCoefficient ((k:ℝ)/131072)| ≤
      |(decode (PopulationForest17.output.getD k (0,0))).re| + 1/10000000000000000 := by
  have herr := sample_error k hk
  have hr := (Complex.abs_re_le_norm
    (decode (PopulationForest17.output.getD k (0,0))-
      dftSum 131072 k (negativeRoot 131072) (fun j => decode (input 131072 j)))).trans herr
  rw [Complex.sub_re, actual_dft_re 131072 k (by norm_num)] at hr
  calc
    _ = |(decode (PopulationForest17.output.getD k (0,0))).re -
        ((decode (PopulationForest17.output.getD k (0,0))).re-cosineSeries 400 realCoefficient ((k:ℝ)/131072))| := by
      congr 1; ring
    _ ≤ |(decode (PopulationForest17.output.getD k (0,0))).re| +
        |(decode (PopulationForest17.output.getD k (0,0))).re-cosineSeries 400 realCoefficient ((k:ℝ)/131072)| := abs_sub _ _
    _ ≤ _ := add_le_add le_rfl hr

theorem actual_average_bound :
    (∑k ∈ Finset.range 131072, |cosineSeries 400 realCoefficient ((k:ℝ)/131072)|)/131072 ≤
      (PopulationForest17.totalAbs:ℝ)/((unit:ℝ)*131072) + 1/10000000000000000 := by
  have hs := Finset.sum_le_sum (fun k hk => actual_sample_abs k (Finset.mem_range.mp hk))
  have hd := div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ)≤131072)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hd
  have hlen : PopulationForest17.output.length = 131072 := by
    simpa using PopulationForest17.complete_execution.output_length
  rw [sum_decoded_real_abs PopulationForest17.output 131072 hlen] at hd
  change _ ≤ ((PopulationForest17.totalAbs:ℝ)/(unit:ℝ) + (131072:ℝ)*(1/10000000000000000))/131072 at hd
  convert hd using 1 <;> ring

lemma quad_eq_checked_accumulator : quadNumerator = PopulationForest17.quad := by
  exact (range_foldl_sum 400 (fun j => 20*j*j*(coefficient j).natAbs)).symm

/-- Kernel mathematical certification of the actual new trace and data.
This theorem uses the justified100ulp real FFT allowance for mass150. It is
not independently labeled source-first PV: the new C source/AST/full-main
output proof must consume this same bound with its own100ulp source word. -/
theorem kernel_periodic_norm :
    (∫ y in (0 : ℝ)..1, |nodalPolynomial Data.affineNodes y|) ≤
      (1681334247971481155 : ℝ) / 1000000000000000000 := by
  have hquad := periodic_integral_bound 131072 (by norm_num)
  have havg := actual_average_bound
  apply hquad.trans
  have hstep := add_le_add havg
    (le_refl ((quadNumerator : ℝ) / (3 * 10000000000000000 * (131072 : ℝ)^2)))
  apply hstep.trans
  rw [quad_eq_checked_accumulator, PopulationForest17.total_checked, PopulationForest17.quad_checked]
  norm_num [unit]

theorem kernel_actual_norm (hBRNorm : SourceBRFourierNormFive) :
    (∫ u : ℝ, |inverseCosine (affineSpectrum Data.affineNodes 80) u|) ≤
      (1681335 / 1000000 : ℝ) := by
  rw [hBRNorm Data.affineNodes 80 (by norm_num)
    (by rw [affineNodes_length]) terminal_zero]
  exact kernel_periodic_norm.trans (by norm_num)


#print axioms decode_input_eq_symmetric
#print axioms massNumerator_bound
#print axioms input_mass_le
#print axioms actual_dft_re
#print axioms affineNodes_eq_map
#print axioms actual_node_eq_coefficient
#print axioms nodalPolynomial_eq_series
#print axioms curvature_bound
#print axioms periodic_integral_bound
#print axioms top_table_shape
#print axioms top_table_length
#print axioms seed_exact
#print axioms all_stage_chains
#print axioms sample_error
#print axioms actual_sample_abs
#print axioms actual_average_bound
#print axioms quad_eq_checked_accumulator
#print axioms kernel_periodic_norm
#print axioms kernel_actual_norm
end RHFrontier.Population.FFTMath
