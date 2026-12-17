import Mathlib
set_option maxHeartbeats 4000000
namespace Stability
noncomputable section
open Real

def P (t : ℝ) := t^5+t^4+2*t^3+6*t^2+24*t
def L (k c v : ℝ) :=
  k*v+(719+5*k)*v^2+(1788+10*k)*v^3+(1934+10*k)*v^4+
  (1006+5*k)*v^5+(206+k)*v^6+c*(1+v)^5
def U (a c u : ℝ) :=
  (72+2*a)*u+(132+2*a)*u^2+(288+4*a)*u^3+(576+12*a)*u^4+
  48*a*u^5+a^2*u^6+2*c*(1+u+2*u^2+6*u^3+24*u^4+a*u^5)+c^2*u^4
def W (t : ℝ) := t^4+2*t^3+5*t^2+16*t+64
def H (t k a c : ℝ) :=
  t^5*(P (t-1)-206-k-c*(t-1))/(t-1)^6 - (P t+a+c*t)^2/t^6

theorem identity (t k a c : ℝ) (ht : 1 < t) :
    H t k a c = 1 - L k c (1/(t-1)) - U a c (1/t) := by
  have hp : 0 < t := by linarith
  have hq : 0 < t-1 := by linarith
  have left : t^5*(P (t-1)-206-k-c*(t-1))/(t-1)^6 =
      W t+1-L k c (1/(t-1)) := by
    unfold L P W
    field_simp
    ring
  have right : (P t+a+c*t)^2/t^6 = W t+U a c (1/t) := by
    unfold P W U
    field_simp
    ring
  unfold H
  rw [left,right]
  ring

theorem endpoint {T t k a c : ℝ} (hT : 1 < T) (ht : T ≤ t)
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hc : 0 ≤ c) : H T k a c ≤ H t k a c := by
  have h0 : 0 < T := by linarith
  have h1 : 0 < T-1 := by linarith
  have h2 : 0 < t := by linarith
  have h3 : 0 < t-1 := by linarith
  have hu : 1/t ≤ 1/T := by gcongr
  have hv : 1/(t-1) ≤ 1/(T-1) := by gcongr
  rw [identity _ _ _ _ hT, identity _ _ _ _ (lt_of_lt_of_le hT ht)]
  unfold L U
  gcongr

def S (x : ℝ) := x * P (log x) / (log x)^6
def Y (f : ℝ → ℝ) (x : ℝ) :=
  (log x)^6/x^2 * ((exp 1*x/log x)*f (x/exp 1) - f x ^2)

theorem robust {T k a c x : ℝ} {f : ℝ → ℝ}
    (hT : 1 < T) (hk : 0 ≤ k) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hx : exp T ≤ x) (hf : 0 ≤ f x)
    (lo : ∀ y, exp (T-1) ≤ y →
      S y - (206+k+c*log y)*y/(log y)^6 ≤ f y)
    (hi : ∀ y, exp (T-1) ≤ y →
      f y ≤ S y + (a+c*log y)*y/(log y)^6) :
    H T k a c ≤ Y f x := by
  have xp := lt_of_lt_of_le (exp_pos T) hx
  have ep := exp_pos (1:ℝ)
  have ht : T ≤ log x := (le_log_iff_exp_le xp).mpr hx
  have tp : 0 < log x := by linarith
  have qp : 0 < log x - 1 := by linarith
  have low := lo (x/exp 1) (by rw [exp_sub]; gcongr)
  have high := hi x ((exp_le_exp.mpr (by linarith : T-1 ≤ T)).trans hx)
  unfold S at low high
  rw [log_div xp.ne' ep.ne', log_exp] at low
  refine (endpoint hT ht hk ha hc).trans ?_
  unfold Y
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ exp 1*x/log x))
      (pow_le_pow_left₀ hf high 2)) (by positivity : 0 ≤ (log x)^6/x^2))
  apply le_of_eq
  unfold H
  field_simp
  ring

#print axioms robust

theorem primeTransfer {p f : ℝ → ℝ} {d x : ℝ}
    (bracket : ∀ y, exp 3400 ≤ y →
      S y + (-166)*y/(log y)^6 < p y ∧ p y < S y + 406*y/(log y)^6)
    (err : ∀ y, exp 3400 ≤ y → |f y - p y| ≤ d*y/(log y)^6)
    (hd : 40 ≤ d) (hx : exp 3401 ≤ x) (hf : 0 ≤ f x) :
    H 3401 (d-40) (406+d) 0 ≤ Y f x := by
  apply robust (by norm_num) (by linarith) (by linarith) le_rfl hx hf
  · intro y hy
    norm_num at hy
    obtain ⟨l,_⟩ := bracket y hy
    have h := (abs_le.mp (err y hy)).1
    simp only [div_eq_mul_inv] at l h ⊢
    linarith
  · intro y hy
    norm_num at hy
    obtain ⟨_,r⟩ := bracket y hy
    have h := (abs_le.mp (err y hy)).2
    simp only [div_eq_mul_inv] at r h ⊢
    linarith

theorem benchmark {p f : ℝ → ℝ} {x : ℝ}
    (bracket : ∀ y, exp 3400 ≤ y →
      S y + (-166)*y/(log y)^6 < p y ∧ p y < S y + 406*y/(log y)^6)
    (err : ∀ y, exp 3400 ≤ y → |f y - p y| ≤ 550*y/(log y)^6)
    (hx : exp 3401 ≤ x) (hf : 0 ≤ f x) :
    26618238/100000000 < Y f x := by
  exact lt_of_lt_of_le (by norm_num [H, P])
    (primeTransfer bracket err (by norm_num) hx hf)

theorem thresholds :
    1/5 < H 3401 (624-40) (406+624) 0 ∧
    H 3401 (625-40) (406+625) 0 < 1/5 ∧
    0 < H 3401 (851-40) (406+851) 0 ∧
    H 3401 (852-40) (406+852) 0 < 0 ∧
    11599/100000 < H 3401 0 (406+40) (1/5) := by
  norm_num [H,P]

#print axioms primeTransfer
#print axioms benchmark
#print axioms thresholds
end
end Stability
