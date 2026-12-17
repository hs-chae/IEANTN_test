from pathlib import Path
import sympy as s
z,K=s.symbols('z K')
t=1/z
q=t-1
d=s.Rational(35,9)
def P(t):return t**5+t**4+2*t**3+6*t**2+24*t
lo=120+720/q-K/q**2-d-q/3
hi=120+720/t+K/t**2+d+t/3
num=s.cancel(81*(1-z)**8/z**2*(t**5*(P(q)+lo)/q**6-(P(t)+hi)**2/t**6))
coeff=s.Poly(num,z)
if coeff.eval(0)!=8712:raise ValueError('constant')
print(s.__version__,coeff.degree(),coeff.eval(0))
formula=' +\n       '.join('('+str(coeff.nth(i)).replace('**','^')+')*z^'+str(i)for i in range(coeff.degree()+1))
code='''import Participant
open Real Filter Topology Stability
noncomputable section
namespace Boundary
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

def poly (K z : ℝ) : ℝ :=
       FORMULA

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
'''.replace('FORMULA',formula)
Path(__import__('sys').argv[1]).write_text(code)
