import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Stability
noncomputable section
open Real

def P (t : ℝ) := t^5+t^4+2*t^3+6*t^2+24*t
def S (x : ℝ) := x*P (log x)/(log x)^6
def Y (f : ℝ → ℝ) (x : ℝ) :=
  (log x)^6/x^2 * ((exp 1*x/log x)*f (x/exp 1) - f x^2)

def D (a b v u : ℝ) :=
  (a-206)*v + (5*a-311)*v^2 + (10*a-272)*v^3 +
  (10*a-126)*v^4 + (5*a-24)*v^5 + a*v^6 +
  (72+2*b)*u + (132+2*b)*u^2 + (288+4*b)*u^3 +
  (576+12*b)*u^4 + 48*b*u^5 + b^2*u^6

def bound (a b T : ℝ) := 1 - D a b (1/(T-1)) (1/T)

lemma mono {a b T t : ℝ} (ha : 206 ≤ a) (hb : 0 ≤ b)
    (hT : 1 < T) (ht : T ≤ t) : bound a b T ≤ bound a b t := by
  have hp : 0 < T-1 := by linarith
  have hq : 0 < t-1 := by linarith
  have ht' : 0 < t := by linarith
  have hT' : 0 < T := by linarith
  have hv := one_div_le_one_div_of_le hp (show T-1 ≤ t-1 by linarith)
  have hu := one_div_le_one_div_of_le hT' ht
  have h1 : 0 ≤ a-206 := by linarith
  have h2 : 0 ≤ 5*a-311 := by linarith
  have h3 : 0 ≤ 10*a-272 := by linarith
  have h4 : 0 ≤ 10*a-126 := by linarith
  have h5 : 0 ≤ 5*a-24 := by linarith
  have h6 : 0 ≤ a := by linarith
  unfold bound D
  gcongr

lemma identity {x t e : ℝ} (hx : 0 < x) (ht : 1 < t) (he : 0 < e)
    (a b : ℝ) :
    t^6/x^2 * (e*x/t * ((x/e)*P (t-1)/(t-1)^6 - a*(x/e)/(t-1)^6)
      - (x*P t/t^6 + b*x/t^6)^2) = bound a b t := by
  have h : 0 < t-1 := by linarith
  have h' : 0 < t := by linarith
  unfold bound D P
  field_simp
  ring

theorem transfer {f : ℝ → ℝ} {a b T : ℝ} (ha : 206 ≤ a) (hb : 0 ≤ b)
    (hT : 1 < T)
    (br : ∀ z ≥ exp (T-1), S z - a*z/log z^6 ≤ f z ∧
      f z ≤ S z + b*z/log z^6)
    {x : ℝ} (hx : exp T ≤ x) (hf : 0 ≤ f x) :
    bound a b T ≤ Y f x := by
  have xp := lt_of_lt_of_le (exp_pos _) hx
  have xt : T ≤ log x := by simpa using log_le_log (exp_pos T) hx
  have tp := lt_of_lt_of_le hT xt
  have h0 : 0 < log x := by linarith
  have h1 := (br x ((exp_le_exp.mpr (show T-1 ≤ T by linarith)).trans hx)).2
  have h2 := (br (x/exp 1) (by rw [exp_sub]; gcongr)).1
  unfold S at h1 h2
  rw [log_div xp.ne' (exp_pos _).ne', log_exp] at h2
  refine (mono ha hb hT xt).trans ?_
  rw [← identity xp tp (exp_pos 1)]
  unfold Y
  gcongr

def Input (p : ℝ → ℝ) : Prop :=
  ∀ z ≥ exp 3400, S z - 166*z/log z^6 < p z ∧
    p z < S z + 406*z/log z^6

theorem robust {p f : ℝ → ℝ} (hp : Input p) {R : ℝ} (hr : 40 ≤ R)
    (he : ∀ z ≥ exp 3400, |f z - p z| ≤ R*z/log z^6)
    {x : ℝ} (hx : exp 3401 ≤ x) (hf : 0 ≤ f x) :
    bound (166+R) (406+R) 3401 ≤ Y f x := by
  refine transfer (by linarith) (by linarith) (by norm_num) ?_ hx hf
  intro z hz
  norm_num at hz
  obtain ⟨hl,hu⟩ := hp z hz
  obtain ⟨el,eu⟩ := abs_le.mp (he z hz)
  constructor <;> rw [add_mul, add_div] <;> linarith

theorem benchmark {p f : ℝ → ℝ} (hp : Input p)
    (he : ∀ z ≥ exp 3400, |f z - p z| ≤ 550*z/log z^6)
    {x : ℝ} (hx : exp 3401 ≤ x) (hf : 0 ≤ f x) :
    2661823/10000000 < Y f x :=
  lt_of_lt_of_le (by norm_num [bound, D]) (robust hp (by norm_num) he hx hf)

theorem tests :
    1/5 < bound (166+624) (406+624) 3401 ∧
    bound (166+625) (406+625) 3401 < 1/5 ∧
    0 < bound (166+851) (406+851) 3401 ∧
    bound (166+852) (406+852) 3401 < 0 := by
  norm_num [bound, D]

#print axioms Stability.transfer
#print axioms Stability.robust
#print axioms Stability.benchmark
#print axioms Stability.tests
end
end Stability
