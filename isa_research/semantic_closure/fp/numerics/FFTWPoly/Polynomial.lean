import FFTWPoly.Specification
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The exact trigonometric-polynomial certificate

The polynomial is nonnegative for every real angle because it is a squared
modulus.  An interval acceptance scan must additionally prove every coefficient
nonnegative, `a₁ > a₀`, and `a₀ > 0`; angle sampling is never a proof input.
-/

namespace ZeroFreeFFT

open scoped BigOperators

noncomputable def unitPhase (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

noncomputable def polynomialValue (d : ℕ) (c : ℕ → ℝ) (θ : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (d + 1), (c j : ℂ) * unitPhase θ ^ j

noncomputable def polynomialCoefficient (d : ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then autocorrelation d c 0 else 2 * autocorrelation d c k

noncomputable def cosinePolynomial (d : ℕ) (c : ℕ → ℝ) (θ : ℝ) : ℝ :=
  autocorrelation d c 0 +
    ∑ k ∈ Finset.range d,
      2 * autocorrelation d c (k + 1) * Real.cos ((k + 1 : ℕ) * θ)

theorem sum_square_decompose {R : Type*} [AddCommMonoid R]
    (n : ℕ) (f : ℕ → ℕ → R) :
    (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, f j k) =
      (∑ j ∈ Finset.range n, f j j) +
        ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range j, (f j k + f k j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, ih]
    ac_rfl

theorem sum_triangle_by_lag {R : Type*} [AddCommMonoid R]
    (d : ℕ) (f : ℕ → ℕ → R) :
    (∑ j ∈ Finset.range (d + 1), ∑ k ∈ Finset.range j, f k (j - k)) =
      ∑ k ∈ Finset.range d, ∑ j ∈ Finset.range (d - (k + 1) + 1), f j (k + 1) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p : Σ _ : ℕ, ℕ => ⟨p.1 - p.2 - 1, p.2⟩)
    (fun p : Σ _ : ℕ, ℕ => ⟨p.2 + p.1 + 1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, k⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · rintro ⟨k, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · rintro ⟨j, k⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    exact Sigma.ext (by dsimp; omega) HEq.rfl
  · rintro ⟨k, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    exact Sigma.ext (by dsimp; omega) HEq.rfl
  · rintro ⟨j, k⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    dsimp
    congr 1
    omega

theorem unitPhase_conj (θ : ℝ) : star (unitPhase θ) = (unitPhase θ)⁻¹ := by
  simp [unitPhase, ← Complex.exp_conj, Complex.exp_neg]

theorem unitPhase_pow (θ : ℝ) (j : ℕ) :
    unitPhase θ ^ j = Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) := by
  rw [unitPhase, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem unitPhase_pow_re (θ : ℝ) (j : ℕ) :
    (unitPhase θ ^ j).re = Real.cos ((j : ℝ) * θ) := by
  rw [unitPhase_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

theorem coefficient_phase_cross_re (c : ℕ → ℝ) (θ : ℝ) (j k : ℕ) :
    (((c j : ℂ) * unitPhase θ ^ j) * star ((c k : ℂ) * unitPhase θ ^ k)).re =
      c j * c k * Real.cos (((j : ℝ) - k) * θ) := by
  have hp : ((c j : ℂ) * unitPhase θ ^ j) * star ((c k : ℂ) * unitPhase θ ^ k) =
      ((c j * c k : ℝ) : ℂ) * (unitPhase θ ^ j * star (unitPhase θ ^ k)) := by
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [hp, Complex.re_ofReal_mul, unitPhase_pow, unitPhase_pow,
    Complex.star_def, ← Complex.exp_conj]
  have hc : (starRingEnd ℂ) ((k : ℂ) * (θ : ℂ) * Complex.I) =
      -((k : ℂ) * (θ : ℂ) * Complex.I) := by simp
  rw [hc, ← Complex.exp_add]
  have ha : (j : ℂ) * (θ : ℂ) * Complex.I + -((k : ℂ) * (θ : ℂ) * Complex.I) =
      ((((j : ℝ) - k) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [ha, Complex.exp_ofReal_mul_I_re]

theorem coefficient_phase_pair (c : ℕ → ℝ) (θ : ℝ) (j k : ℕ) (hkj : k ≤ j) :
    (((c j : ℂ) * unitPhase θ ^ j) * star ((c k : ℂ) * unitPhase θ ^ k)).re +
      (((c k : ℂ) * unitPhase θ ^ k) * star ((c j : ℂ) * unitPhase θ ^ j)).re =
        2 * c k * c j * Real.cos ((j - k : ℕ) * θ) := by
  rw [coefficient_phase_cross_re, coefficient_phase_cross_re]
  have hdiff : ((j - k : ℕ) : ℝ) = (j : ℝ) - k := Nat.cast_sub hkj
  have hneg : (k : ℝ) - j = -((j - k : ℕ) : ℝ) := by rw [hdiff]; ring
  rw [← hdiff, hneg, neg_mul, Real.cos_neg]
  ring

theorem normSq_polynomialValue (d : ℕ) (c : ℕ → ℝ) (θ : ℝ) :
    Complex.normSq (polynomialValue d c θ) = cosinePolynomial d c θ := by
  let f : ℕ → ℕ → ℝ := fun j k =>
    (((c j : ℂ) * unitPhase θ ^ j) * star ((c k : ℂ) * unitPhase θ ^ k)).re
  calc
    _ = (polynomialValue d c θ * star (polynomialValue d c θ)).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    _ = ∑ j ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1), f j k := by
      simp only [polynomialValue, star_sum, Finset.sum_mul, Finset.mul_sum,
        Complex.re_sum, f]
      rw [Finset.sum_comm]
    _ = (∑ j ∈ Finset.range (d + 1), f j j) +
        ∑ j ∈ Finset.range (d + 1), ∑ k ∈ Finset.range j, (f j k + f k j) :=
      sum_square_decompose (d + 1) f
    _ = autocorrelation d c 0 +
        ∑ j ∈ Finset.range (d + 1), ∑ k ∈ Finset.range j,
          2 * c k * c (k + (j - k)) * Real.cos ((j - k : ℕ) * θ) := by
      congr 1
      · simp only [f, coefficient_phase_cross_re, sub_self, zero_mul,
          Real.cos_zero, mul_one, autocorrelation, Nat.sub_zero, Nat.add_zero]
      · apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro k hk
        have hkj : k ≤ j := Nat.le_of_lt (Finset.mem_range.mp hk)
        rw [show k + (j - k) = j by omega]
        exact coefficient_phase_pair c θ j k hkj
    _ = cosinePolynomial d c θ := by
      rw [sum_triangle_by_lag d
        (fun j k => 2 * c j * c (j + k) * Real.cos ((k : ℝ) * θ))]
      unfold cosinePolynomial
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [autocorrelation, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring

theorem cosinePolynomial_nonnegative (d : ℕ) (c : ℕ → ℝ) (θ : ℝ) :
    0 ≤ cosinePolynomial d c θ := by
  rw [← normSq_polynomialValue]
  exact Complex.normSq_nonneg _

theorem polynomialValue_expansion (d : ℕ) (c : ℕ → ℝ) (θ : ℝ) :
    polynomialValue d c θ = ∑ j ∈ Finset.range (d + 1),
      (c j : ℂ) * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) := by
  simp only [polynomialValue, unitPhase_pow]

theorem cosinePolynomial_eq_coefficients (d : ℕ) (c : ℕ → ℝ) (θ : ℝ) :
    cosinePolynomial d c θ = polynomialCoefficient d c 0 +
      ∑ k ∈ Finset.range d,
        polynomialCoefficient d c (k + 1) * Real.cos ((k + 1 : ℕ) * θ) := by
  simp [cosinePolynomial, polynomialCoefficient]

theorem squaredModulus_identity (d : ℕ) (c : ℕ → ℝ) (θ : ℝ) :
    ‖∑ j ∈ Finset.range (d + 1),
      (c j : ℂ) * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I)‖ ^ 2 =
        polynomialCoefficient d c 0 + ∑ k ∈ Finset.range d,
          polynomialCoefficient d c (k + 1) * Real.cos ((k + 1 : ℕ) * θ) := by
  rw [← polynomialValue_expansion d c θ, Complex.sq_norm, normSq_polynomialValue,
    cosinePolynomial_eq_coefficients]

structure PolynomialCertificate (d : ℕ) (c : ℕ → ℝ) : Prop where
  coefficient_nonnegative : ∀ k ≤ d, 0 ≤ polynomialCoefficient d c k
  first_exceeds_constant : polynomialCoefficient d c 0 < polynomialCoefficient d c 1
  constant_positive : 0 < polynomialCoefficient d c 0
  global_nonnegative : ∀ θ : ℝ, 0 ≤ cosinePolynomial d c θ

theorem polynomialCertificate_of_enclosures (d : ℕ) (hd : 1 ≤ d) (c : ℕ → ℝ)
    (lo hi : ℕ → ℝ)
    (henclose : ∀ k ≤ d, lo k ≤ autocorrelation d c k ∧ autocorrelation d c k ≤ hi k)
    (hnonneg : ∀ k ≤ d, 0 ≤ lo k)
    (hfirst : hi 0 < 2 * lo 1) (hpositive : 0 < lo 0) :
    PolynomialCertificate d c := by
  constructor
  · intro k hk
    have hr := le_trans (hnonneg k hk) (henclose k hk).1
    by_cases hk0 : k = 0
    · simpa [polynomialCoefficient, hk0] using hr
    · simpa [polynomialCoefficient, hk0] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr
  · simp only [polynomialCoefficient, ite_true, one_ne_zero, ite_false]
    have h0 := (henclose 0 (Nat.zero_le d)).2
    have h1 := (henclose 1 hd).1
    linarith
  · simp only [polynomialCoefficient, ite_true]
    exact lt_of_lt_of_le hpositive (henclose 0 (Nat.zero_le d)).1
  · exact cosinePolynomial_nonnegative d c

end ZeroFreeFFT
