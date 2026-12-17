import Participant
open Real Filter Topology Stability
noncomputable section
namespace Boundary
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

def poly (K z : ℝ) : ℝ :=
       (8712)*z^0 +
       (443772 - 243*K)*z^1 +
       (1134*K - 1939158)*z^2 +
       (3676740 - 3564*K)*z^3 +
       (6156*K - 4726966)*z^4 +
       (2368616 - 7506*K)*z^5 +
       (126*K + 3931592)*z^6 +
       (95294384 - 30168*K)*z^7 +
       (-81*K^2 + 538776*K - 595622152)*z^8 +
       (648*K^2 - 2371446*K + 1538259416)*z^9 +
       (-2268*K^2 + 5322906*K - 2235282601)*z^10 +
       (4536*K^2 - 7143804*K + 1978314710)*z^11 +
       (-5670*K^2 + 6000444*K - 1064209465)*z^12 +
       (4536*K^2 - 3109302*K + 321472800)*z^13 +
       (-2268*K^2 + 913050*K - 41990400)*z^14 +
       (648*K^2 - 116640*K)*z^15 +
       (-81*K^2)*z^16

def lowerK (K z : ℝ) := 35/9 - 326 - 720*z + K*z^2
def upperA (K z : ℝ) := 120 + 35/9 + 720*z + K*z^2
def worst (K t : ℝ) := H t (lowerK K (1/(t-1))) (upperA K (1/t)) (1/3)

theorem exact_scale (K t : ℝ) (ht : 1 < t) :
    81*(1-1/t)^8 * worst K t = (1/t)^2 * poly K (1/t) := by
  have tp : 0 < t := by linarith
  have qp : 0 < t-1 := by linarith
  rw [worst, Stability.identity _ _ _ _ ht]
  unfold L U lowerK upperA poly
  field_simp
  ring

theorem corrected_sign (K : ℝ) : ∀ᶠ t : ℝ in atTop, 0 < worst K t := by
  have hc : Continuous (poly K) := by unfold poly; fun_prop
  have hp : Tendsto (fun t : ℝ ↦ poly K (1/t)) atTop (𝓝 8712) := by
    have e : poly K 0 = 8712 := by norm_num [poly]
    rw [← e]
    simpa [Function.comp_def] using (hc.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  filter_upwards [hp.eventually (lt_mem_nhds (show (0:ℝ) < 8712 by norm_num)),
    eventually_gt_atTop (1:ℝ)] with t h ht
  change 0 < poly K (1/t) at h
  have tp : 0 < t := by linarith
  have q : 0 < 81*(1-1/t)^8 * worst K t := by
    rw [exact_scale K t ht]
    positivity
  exact pos_of_mul_pos_right q (by positivity)

theorem positive_tail (K : ℝ) {f : ℝ → ℝ}
    (nn : ∀ y > 0, 0 ≤ f y)
    (lo : ∀ᶠ t : ℝ in atTop, S (exp t) - (206+lowerK K (1/t)+1/3*t)*exp t/t^6 ≤ f (exp t))
    (hi : ∀ᶠ t : ℝ in atTop, f (exp t) ≤ S (exp t) + (upperA K (1/t)+1/3*t)*exp t/t^6) :
    ∀ᶠ t : ℝ in atTop, 0 < Y f (exp t) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 lo
  filter_upwards [corrected_sign K, hi, eventually_ge_atTop (T+1), eventually_gt_atTop (1:ℝ)]
    with t good high ht he
  have low := hT (t-1) (by linarith)
  have tp : 0 < t := by linarith
  have qp : 0 < t-1 := by linarith
  have hf := nn (exp t) (exp_pos t)
  refine lt_of_lt_of_le good ?_
  unfold S at low high
  rw [log_exp] at high low
  rw [exp_sub] at low
  unfold Y
  rw [log_exp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ exp 1 * exp t / t))
      (pow_le_pow_left₀ hf high 2)) (by positivity : 0 ≤ t^6/(exp t)^2))
  apply le_of_eq
  unfold worst H
  field_simp
  ring

#print axioms Boundary.exact_scale
#print axioms Boundary.positive_tail

noncomputable def primes (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊
def expansion (K : ℝ) : Prop :=
    ∀ᶠ t : ℝ in atTop, |primes (exp t) - (S (exp t) + (120+720/t)*exp t/t^6)| ≤
      K*(1/t)^2*exp t/t^6

theorem equality_case (K : ℝ) (hp : expansion K) {f : ℝ → ℝ}
    (nn : ∀ y > 0, 0 ≤ f y)
    (er : ∀ᶠ t : ℝ in atTop, |f (exp t) - primes (exp t)| ≤ (35/9+1/3*t)*exp t/t^6) :
    ∀ᶠ x : ℝ in atTop, 0 < Y f x := by
  have evt : ∀ᶠ t : ℝ in atTop, 0 < Y f (exp t) := by
    apply positive_tail K nn
    · filter_upwards [show ∀ᶠ t : ℝ in atTop, _ from hp, er] with t a b
      unfold lowerK
      simp only [div_eq_mul_inv] at a b ⊢
      linarith only [(abs_le.mp a).1, (abs_le.mp b).1]
    · filter_upwards [show ∀ᶠ t : ℝ in atTop, _ from hp, er] with t a b
      unfold upperA
      simp only [div_eq_mul_inv] at a b ⊢
      linarith only [(abs_le.mp a).2, (abs_le.mp b).2]
  filter_upwards [Real.tendsto_log_atTop.eventually evt, eventually_gt_atTop (0:ℝ)] with x h hx
  rwa [exp_log hx] at h
#print axioms Boundary.equality_case
end Boundary
