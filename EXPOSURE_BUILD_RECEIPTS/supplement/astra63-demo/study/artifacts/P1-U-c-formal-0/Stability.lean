import Mathlib

noncomputable section
open Real
namespace Stability

def P (u : ℝ) := 1 + u + 2*u^2 + 6*u^3 + 24*u^4
def S (x : ℝ) := x * (1/log x) * P (1/log x)
def err (r c x : ℝ) := x * (r * (1/log x)^6 + c * (1/log x)^5)
def Y (f : ℝ → ℝ) (x : ℝ) :=
  (log x)^6 / x^2 * (exp 1 * x / log x * f (x / exp 1) - f x ^ 2)

def D (a v : ℝ) :=
  v*((a-206) + (5*a-311)*v + (10*a-272)*v^2 +
    (10*a-126)*v^3 + (5*a-24)*v^4 + a*v^5)
def Q (u : ℝ) := 72*u + 132*u^2 + 288*u^3 + 576*u^4
def H (a b c u v : ℝ) :=
  1 - D a v - c*(1+v)^5 - Q u - 2*(b*u+c)*P u - (b*u+c)^2*u^4
def R (t : ℝ) := t^4 + 2*t^3 + 5*t^2 + 16*t + 64

set_option maxHeartbeats 2000000

lemma mono {a b c u v U V : ℝ} (ha : 206 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u ≤ U) (hv' : v ≤ V) :
    H a b c U V ≤ H a b c u v := by
  have ha0 : 0 ≤ a := by linarith
  have h1 : 0 ≤ a-206 := by linarith
  have h2 : 0 ≤ 5*a-311 := by linarith
  have h3 : 0 ≤ 10*a-272 := by linarith
  have h4 : 0 ≤ 10*a-126 := by linarith
  have h5 : 0 ≤ 5*a-24 := by linarith
  have hU := hu.trans hu'
  have hV := hv.trans hv'
  unfold H D P Q
  gcongr

lemma leftId (a c x t : ℝ) (hx : 0 < x) (ht : 1 < t) :
    t^6 / x^2 * (exp 1*x/t *
      ((x/exp 1)*(1/(t-1))*P (1/(t-1)) -
      (x/exp 1)*(a*(1/(t-1))^6 + c*(1/(t-1))^5))) =
    R t + 1 - D a (1/(t-1)) - c*(1+1/(t-1))^5 := by
  have ht0 : 0 < t := by linarith
  have hs : 0 < t-1 := by linarith
  unfold R D P
  field_simp
  ring

lemma rightId (b c x t : ℝ) (hx : 0 < x) (ht : 0 < t) :
    t^6 / x^2 * (x*(1/t)*P (1/t) + x*(b*(1/t)^6+c*(1/t)^5))^2 =
    R t + Q (1/t) + 2*(b*(1/t)+c)*P (1/t) + (b*(1/t)+c)^2*(1/t)^4 := by
  unfold R Q P
  field_simp
  ring

theorem transfer {a b c T : ℝ} {f : ℝ → ℝ} (ha : 206 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hT : 1 < T)
    (bound : ∀ z, exp (T-1) ≤ z →
      S z - err a c z < f z ∧ f z < S z + err b c z)
    (hf : ∀ z, 0 < z → 0 ≤ f z)
    {x : ℝ} (hx : exp T ≤ x) :
    H a b c (1/T) (1/(T-1)) < Y f x := by
  have hx0 := (exp_pos T).trans_le hx
  have ht := (le_log_iff_exp_le hx0).mpr hx
  have ht1 := hT.trans_le ht
  have ht0 : 0 < log x := by linarith
  have hs : 0 < log x - 1 := by linarith
  have hl := (bound (x / exp 1) (by
    rw [Real.exp_sub]; exact div_le_div_of_nonneg_right hx (exp_pos _).le)).1
  have hr := (bound x ((Real.exp_le_exp.mpr (by linarith : T-1 ≤ T)).trans hx)).2
  have hh := pow_lt_pow_left₀ hr (hf x hx0) (by decide : (2:ℕ) ≠ 0)
  have he := mul_lt_mul_of_pos_left
    (sub_lt_sub (mul_lt_mul_of_pos_left hl (by positivity : 0 < exp 1*x/log x)) hh)
    (by positivity : 0 < (log x)^6 / x^2)
  refine lt_of_le_of_lt (mono ha hb hc (by positivity : 0 ≤ 1/log x)
    (by positivity : 0 ≤ 1/(log x-1))
    (one_div_le_one_div_of_le (by linarith) ht)
    (one_div_le_one_div_of_le (by linarith) (sub_le_sub_right ht 1))) ?_
  unfold S err at he
  rw [Real.log_div hx0.ne' (exp_pos _).ne', Real.log_exp, mul_sub,
      leftId a c x (log x) hx0 ht1, rightId b c x (log x) hx0 ht0] at he
  refine lt_of_eq_of_lt ?_ he
  unfold H
  ring

def Input (p : ℝ → ℝ) : Prop :=
  ∀ z, exp 3400 ≤ z →
    S z - err 166 0 z < p z ∧ p z < S z + err 406 0 z

def Budget (p f : ℝ → ℝ) (r c : ℝ) : Prop :=
  ∀ z, exp 3400 ≤ z → |f z - p z| ≤ err r c z

theorem robust {p f : ℝ → ℝ} {r c T x : ℝ} (hp : Input p)
    (hf : ∀ z, 0 < z → 0 ≤ f z) (h : Budget p f r c)
    (hr : 40 ≤ r) (hc : 0 ≤ c) (hT : 3401 ≤ T) (hx : exp T ≤ x) :
    H (166+r) (406+r) c (1/T) (1/(T-1)) < Y f x := by
  refine transfer (by linarith) (by linarith) hc (by linarith) ?_ hf hx
  intro z hz
  have hz' : exp 3400 ≤ z :=
    (Real.exp_le_exp.mpr (by linarith : 3400 ≤ T-1)).trans hz
  obtain ⟨h1, h2⟩ := hp z hz'
  obtain ⟨h3, h4⟩ := abs_le.mp (h z hz')
  unfold err at *
  constructor <;> linarith only [h1,h2,h3,h4]

theorem benchmark {p f : ℝ → ℝ} {x : ℝ} (hp : Input p)
    (hf : ∀ z, 0 < z → 0 ≤ f z) (h : Budget p f 550 0)
    (hx : exp 3401 ≤ x) : 266182/1000000 < Y f x := by
  refine lt_trans ?_ (robust hp hf h (by norm_num) (by norm_num) le_rfl hx)
  norm_num [H,D,Q,P]

theorem enlarged {p f : ℝ → ℝ} {x : ℝ} (hp : Input p)
    (hf : ∀ z, 0 < z → 0 ≤ f z) (h : Budget p f 624 0)
    (hx : exp 3401 ≤ x) : 1/5 < Y f x := by
  refine lt_trans ?_ (robust hp hf h (by norm_num) (by norm_num) le_rfl hx)
  norm_num [H,D,Q,P]

theorem mixed {p f : ℝ → ℝ} {x : ℝ} (hp : Input p)
    (hf : ∀ z, 0 < z → 0 ≤ f z) (h : Budget p f 550 (1/50))
    (hx : exp 3401 ≤ x) : 1/5 < Y f x := by
  refine lt_trans ?_ (robust hp hf h (by norm_num) (by norm_num) le_rfl hx)
  norm_num [H,D,Q,P]

#print axioms transfer
#print axioms robust
#print axioms benchmark
#print axioms enlarged
#print axioms mixed
end Stability
