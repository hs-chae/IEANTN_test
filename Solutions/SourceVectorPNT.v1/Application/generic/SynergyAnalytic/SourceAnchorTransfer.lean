/- The density profile may be anchored anywhere from300 onward. The count
polynomial stays at its valid300/100 anchor: fixed truncation exp(L/3) does not
permit replacing that count anchor by A/100 when A>300. Same14 analytic inputs. -/
import SynergyAnalytic.MomentAnt300
namespace SynergyAnalytic
open Real Set IEANTN WinnerOriginalScalars WinnerNewHeightSource WinnerDirectKernel
open WinnerDensityA CH2QRH
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 100000

/-- Profile anchor A and count anchor300 are intentionally different. -/
theorem raw_ray_anchor_of_budget {a c D : Nat→ℝ} {n : Nat} {A B : ℝ}
    (monotone : Monotone a) (first : a 0=WinnerOriginalScalars.height)
    (last : a n=Real.exp 60) (anchor : 300 ≤ A)
    (budget : spectralBase 300 100+profileCoefficient a c D n A ≤ B)
    (h : PrimaryInputs (3681/10000) (3599/10000))
    (caps : ActualHeightCaps a c D n)
    (hrvm : ZeroCount.v1.rvm_error_bound) (hsmall : ZeroCount.v1.rvm_error_small)
    (hlow : LowZeroes.v1.no_zeroes_below_first_ordinate)
    (hRH : RiemannHypothesisUpTo WinnerOriginalScalars.height)
    (hQRH : ZetaZeroFreeHalfPlane (7/8)) {L : ℝ} (future : A ≤ L) :
    rawSpectral (Real.exp (L/3)) (Real.exp L)*Real.exp (L/8) ≤ B := by
  have large : 300 ≤ L:=anchor.trans future
  have thousand : (1000:ℝ) ≤ Real.exp (L/3) := by
    calc
      (1000:ℝ) ≤ 2^100 := by norm_num
      _ ≤ (Real.exp 1)^100 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (1:ℝ)]) 100
      _ = Real.exp 100 := by rw [←Real.exp_nat_mul];norm_num
      _ ≤ Real.exp (L/3) := Real.exp_le_exp.mpr (by linarith)
  have truncation : Real.exp 100 ≤ Real.exp (L/3) :=
    Real.exp_le_exp.mpr (by linarith)
  have spectral:=actual_spectral_from_continuous_envelope hrvm hsmall hlow thousand
    (Real.exp_pos L) (by linarith : 0 ≤ A)
    (by simpa only [Real.log_exp] using future) hQRH
    (ordinateProfile a c D n) (ordinateProfile_continuous a c D n)
    (fun s hs=>source_ordinate_from_count_cells_at100 monotone first last h caps hRH
      hs.1 hs.2 truncation)
  have base:=density_count_base_row (L₀:=300) (L:=L) (τ:=100) (t:=Real.exp (L/3))
    (by norm_num) large (by norm_num) (by linarith)
    (by rw [Real.log_exp];norm_num;linarith)
  have power : (Real.exp L)^((1:ℝ)/8)=Real.exp (L/8) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos L),Real.log_exp]
    congr 1
    ring
  rw [power,Real.log_exp,ordinate_paired_coefficient] at spectral
  exact (spectral.trans (add_le_add base le_rfl)).trans budget

theorem pi_anchor_from_budget {a c D : Nat→ℝ} {n : Nat} {A B : ℝ}
    (monotone : Monotone a) (first : a 0=WinnerOriginalScalars.height)
    (last : a n=Real.exp 60) (anchor : 300 ≤ A)
    (budget : spectralBase 300 100+profileCoefficient a c D n A ≤ B)
    (caps : ActualHeightCaps a c D n)
    (h : PrimaryInputs (3681/10000) (3599/10000))
    (hCHJ : OriginalCHJSource) (hrvm : ZeroCount.v1.rvm_error_bound)
    (hsmall : ZeroCount.v1.rvm_error_small)
    (hlow : LowZeroes.v1.no_zeroes_below_first_ordinate)
    (hRH : RiemannHypothesisUpTo WinnerOriginalScalars.height)
    (hQRH : ZetaZeroFreeHalfPlane (7/8)) :
    HasPowerLogBound Eπ ((1+1/1000000000)*B+1/1000000000000+1/100000000)
      0 (7/8) (Real.exp A) :=
  rh_pi_ray_of_budgets hCHJ hQRH hlow anchor
    (fun L future=>raw_ray_anchor_of_budget monotone first last anchor budget h caps
      hrvm hsmall hlow hRH hQRH future)
    (fun L future=>low_paired_kernel_tiny hQRH hRH hrvm hsmall hlow (anchor.trans future))

theorem psi_anchor_from_budget {a c D : Nat→ℝ} {n : Nat} {A B : ℝ}
    (monotone : Monotone a) (first : a 0=WinnerOriginalScalars.height)
    (last : a n=Real.exp 60) (anchor : 300 ≤ A)
    (budget : spectralBase 300 100+profileCoefficient a c D n A ≤ B)
    (caps : ActualHeightCaps a c D n)
    (h : PrimaryInputs (3681/10000) (3599/10000))
    (hCHJ : OriginalCHJSource) (hrvm : ZeroCount.v1.rvm_error_bound)
    (hsmall : ZeroCount.v1.rvm_error_small)
    (hlow : LowZeroes.v1.no_zeroes_below_first_ordinate)
    (hRH : RiemannHypothesisUpTo WinnerOriginalScalars.height)
    (hQRH : ZetaZeroFreeHalfPlane (7/8)) :
    HasPowerLogBound Eψ (B+1/100000000) 0 (7/8) (Real.exp A) := by
  intro x hx
  have positiveX : 0 < x:=(Real.exp_pos A).trans_le hx
  let L:=Real.log x
  have future : A ≤ L := by
    have q:=Real.log_le_log (Real.exp_pos A) hx
    simpa only [Real.log_exp] using q
  have raw:=raw_ray_anchor_of_budget monotone first last anchor budget h caps
    hrvm hsmall hlow hRH hQRH future
  have normalized:=direct_psi_normalized_of_raw hCHJ hQRH hlow (anchor.trans future) raw
  have heq : Real.exp L=x:=Real.exp_log positiveX
  have bound : Eψ (Real.exp L) ≤ (B+1/100000000)*Real.exp (-L/8) := by
    have inverse : Real.exp (-L/8)=1/Real.exp (L/8) := by
      rw [show -L/8= -(L/8) by ring,Real.exp_neg,one_div]
    rw [inverse,mul_one_div]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr normalized
  rw [heq] at bound
  have power : x^(-(1:ℝ)/8)=Real.exp (-L/8) := by
    rw [Real.rpow_def_of_pos positiveX]
    dsimp only [L]
    congr 1
    ring
  simp only [pow_zero,mul_one,show (7/8:ℝ)-1= -1/8 by norm_num]
  rw [power]
  exact bound

theorem pi_psi_anchor_of_finite {a c D : Nat→ℝ} {n : Nat} {A B : ℝ}
    (monotone : Monotone a) (first : a 0=WinnerOriginalScalars.height)
    (last : a n=Real.exp 60) (anchor : 300 ≤ A) (nonnegative : 0 ≤ B)
    (finite : finiteCoefficient (fun i=>2*((1/a i-1/a (i+1))*c i)) D n A ≤ B)
    (caps : ActualHeightCaps a c D n)
    (h : PrimaryInputs (3681/10000) (3599/10000))
    (hCHJ : OriginalCHJSource) (hrvm : ZeroCount.v1.rvm_error_bound)
    (hsmall : ZeroCount.v1.rvm_error_small)
    (hlow : LowZeroes.v1.no_zeroes_below_first_ordinate)
    (hRH : RiemannHypothesisUpTo WinnerOriginalScalars.height)
    (hQRH : ZetaZeroFreeHalfPlane (7/8)) :
    HasPowerLogBound Eπ (finitePNTCoefficient B A) 0 (7/8) (Real.exp A) ∧
    HasPowerLogBound Eψ (finitePNTCoefficient B A) 0 (7/8) (Real.exp A) := by
  have profile:=profile_of_finite anchor finite
  have budget : spectralBase 300 100+profileCoefficient a c D n A ≤
      1/1000000000000+B+momentTail A := by
    linarith [spectralBase_300_tiny]
  have pi:=pi_anchor_from_budget monotone first last anchor budget caps
    h hCHJ hrvm hsmall hlow hRH hQRH
  have psi:=psi_anchor_from_budget monotone first last anchor budget caps
    h hCHJ hrvm hsmall hlow hRH hQRH
  have positiveTail : 0 ≤ momentTail A := by
    unfold momentTail
    have positiveA : 0 < A:=by linarith
    have tailDenominator : 0 < A-160:=by linarith
    have countDenominator : 0 < A-880/3:=by linarith
    positivity
  have widen : (1/1000000000000+B+momentTail A)+1/100000000 ≤
      finitePNTCoefficient B A := by
    unfold finitePNTCoefficient
    nlinarith
  refine ⟨pi,?_⟩
  intro x hx
  have value:=psi x hx
  have positiveX : 0 < x:=(Real.exp_pos A).trans_le hx
  simp only [pow_zero,mul_one] at value ⊢
  exact value.trans (mul_le_mul_of_nonneg_right widen (by positivity))

#print axioms raw_ray_anchor_of_budget
#print axioms pi_anchor_from_budget
#print axioms psi_anchor_from_budget
#print axioms pi_psi_anchor_of_finite
end SynergyAnalytic
