import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option maxHeartbeats 4000000
namespace Stability

def P (a h z : ℝ) := 1+z+2*z^2+6*z^3+(24+a)*z^4+h*z^5

def loss (b c u : ℝ) :=
    (838+3*b+25*c)*u
  + (5628+23*b+99*c)*u^2
  + (18410+87*b+253*c)*u^3
  + (42520+221*b+488*c+c^2)*u^4
  + (84920+432*b+1444*c+2*b*c+2*c^2)*u^5
  + (256828+1342*b+1342*c+(b+c)^2)*u^6
  + (67660+462*b+330*c)*u^7
  + (50467+330*b+165*c)*u^8
  + (26002+165*b+55*c)*u^9
  + (8860+55*b+11*c)*u^10
  + (1802+11*b+c)*u^11
  + (166+b)*u^12

noncomputable def F (b c u : ℝ) :=
  ((1+u)^5 * P (-c) (-166-b) u -
   (1+u)^4 * (P c (406+b) (u/(1+u)))^2) / u^4

theorem identity (b c u : ℝ) (hu : 0 < u) :
    F b c u * (1+u)^6 = 1-3*c-loss b c u := by
  have e : (1+u)^5 * P c (406+b) (u/(1+u)) =
      1+6*u+16*u^2+28*u^3+(51+c)*u^4+(440+b+c)*u^5 := by
    unfold P
    field_simp
    ring
  unfold F
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity : u^4 ≠ 0)]
  calc
    _ = (1+u)^11 * P (-c) (-166-b) u -
        ((1+u)^5 * P c (406+b) (u/(1+u)))^2 := by ring
    _ = _ := by rw [e]; unfold loss P; ring

theorem endpoint {b c u w r : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : 0 < u) (hw : u ≤ w) (hr : 0 ≤ r)
    (test : r ≤ F b c w) : r ≤ F b c u := by
  have hw' := hu.trans_le hw
  have mon : loss b c u ≤ loss b c w := by
    unfold loss
    gcongr
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (1+u)^6)
  calc
    _ ≤ r * (1+w)^6 := by gcongr
    _ ≤ F b c w * (1+w)^6 := by gcongr
    _ ≤ _ := by rw [identity _ _ _ hw', identity _ _ _ hu]; gcongr

theorem test624 : (1:ℝ)/5 ≤ F 624 0 (1/3400) := by norm_num [F,P]
theorem test550 : (266182:ℝ)/1000000 ≤ F 550 0 (1/3400) := by norm_num [F,P]

#print axioms endpoint
#print axioms test550

open Real
noncomputable def S (x : ℝ) := x * P 0 0 (1/log x) / log x
noncomputable def Y (f : ℝ → ℝ) (x : ℝ) :=
  log x ^ 6 / x^2 * (exp 1 * x / log x * f (x / exp 1) - f x ^2)

def Input (p f : ℝ → ℝ) (A b c : ℝ) :=
  ∀ x : ℝ, exp A ≤ x →
    S x - 166*x/log x^6 < p x ∧ p x < S x + 406*x/log x^6 ∧
    |f x - p x| ≤ (b+c*log x)*x/log x^6

theorem edges {p f : ℝ → ℝ} {A b c x : ℝ} (hA : 0 < A)
    (h : Input p f A b c) (hx : exp A ≤ x) :
    P (-c) (-166-b) (1/log x) < log x * f x / x ∧
    log x * f x / x < P c (406+b) (1/log x) := by
  have xp := (exp_pos A).trans_le hx
  have tp := hA.trans_le ((le_log_iff_exp_le xp).mpr hx)
  obtain ⟨lo,hi,err⟩ := h x hx
  obtain ⟨l,r⟩ := abs_le.mp err
  have eq (a d : ℝ) : P a d (1/log x) =
      log x * (S x + (d+a*log x)*x/log x^6) / x := by
    unfold S P
    field_simp
    ring
  rw [eq, eq c]
  constructor
  · apply div_lt_div_of_pos_right _ xp
    apply mul_lt_mul_of_pos_left _ tp
    simp only [div_eq_mul_inv] at lo l ⊢
    linarith
  · apply div_lt_div_of_pos_right _ xp
    apply mul_lt_mul_of_pos_left _ tp
    simp only [div_eq_mul_inv] at hi r ⊢
    linarith

theorem stability {p f : ℝ → ℝ} {A b c x r : ℝ}
    (hA : 0 < A) (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (h : Input p f A b c) (test : r ≤ F b c (1/A))
    (hx : exp (A+1) ≤ x) (hf : 0 ≤ f x) : r < Y f x := by
  have xp := (exp_pos _).trans_le hx
  have ht := (le_log_iff_exp_le xp).mpr hx
  have hs : A ≤ log x - 1 := by linarith
  have sp := hA.trans_le hs
  have tp : 0 < log x := by linarith
  have h1 : exp A ≤ x/exp 1 := by
    rw [le_div_iff₀ (exp_pos _), ← exp_add]; exact hx
  have h2 : exp A ≤ x := (exp_le_exp.mpr (by linarith : A ≤ A+1)).trans hx
  let u := 1/(log x - 1)
  have hu : 0 < u := by unfold u; positivity
  have hw : u ≤ 1/A := one_div_le_one_div_of_le hA hs
  have el := (edges hA h h1).1
  rw [log_div xp.ne' (exp_pos _).ne', log_exp] at el
  have er := (edges hA h h2).2
  have ev : u/(1+u) = 1/log x := by
    unfold u
    field_simp
    ring
  have er2 : (log x * f x / x)^2 < (P c (406+b) (1/log x))^2 := by
    exact pow_lt_pow_left₀ er (by positivity) (by decide)
  apply lt_of_le_of_lt (endpoint hb hc hu hw hr test)
  unfold F
  rw [ev]
  calc
    _ < ((1+u)^5 * ((log x-1) * f (x/exp 1) / (x/exp 1)) -
          (1+u)^4 * (log x * f x / x)^2) / u^4 := by
      apply div_lt_div_of_pos_right _ (by positivity)
      exact sub_lt_sub (mul_lt_mul_of_pos_left el (by positivity))
        (mul_lt_mul_of_pos_left er2 (by positivity))
    _ = Y f x := by
      have e : 1+u = log x * u := by unfold u; field_simp; ring
      rw [e]
      unfold Y u
      field_simp

theorem benchmark {p f : ℝ → ℝ} {x : ℝ} (h : Input p f 3400 550 0)
    (hx : exp 3401 ≤ x) (hf : 0 ≤ f x) : 266182/1000000 < Y f x := by
  apply stability (by norm_num) (by norm_num) (by norm_num) (by norm_num) h test550 _ hf
  norm_num
  exact hx
#print axioms benchmark
#print axioms stability
#print axioms test624
end Stability
