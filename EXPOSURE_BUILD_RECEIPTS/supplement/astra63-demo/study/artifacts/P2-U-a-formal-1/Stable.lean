import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

noncomputable section
namespace Stability
open Real
set_option maxHeartbeats 2000000

def H (t w : ℝ) := t^5 + t^4 + 2*t^3 + 6*t^2 + 24*t + w
def S (y : ℝ) := y * (1/log y + 1/(log y)^2 + 2/(log y)^3 +
                              6/(log y)^4 + 24/(log y)^5)

-- q is excess budget over 318.
def D (q z : ℝ) := q*z + (719+5*q)*z^2 + (1788+10*q)*z^3 +
  (1934+10*q)*z^4 + (1006+5*q)*z^5 + (206+q)*z^6

def J (b u : ℝ) := (72+2*b)*u + (132+2*b)*u^2 + (288+4*b)*u^3 +
  (576+12*b)*u^4 + 48*b*u^5 + b^2*u^6

def bound (q t : ℝ) := 1 - D q (1/(t-1)) - J (447+q) (1/t)

theorem expand (q t : ℝ) (ht : 1 < t) :
    t^5 * H (t-1) (-206-q) / (t-1)^6 - H t (447+q)^2 / t^6 = bound q t := by
  have hp : 0 < t := by linarith
  have hv : 0 < t-1 := by linarith
  unfold H bound D J
  field_simp
  ring

theorem mono {q s t : ℝ} (hq : 0 ≤ q) (hs : 1 < s) (h : s ≤ t) :
    bound q s ≤ bound q t := by
  have hs' : 0 < s-1 := by linarith
  have ht' : 0 < t-1 := by linarith
  have sp : 0 < s := by linarith
  have tp : 0 < t := by linarith
  have hu := one_div_le_one_div_of_le sp h
  have hz := one_div_le_one_div_of_le hs' (sub_le_sub_right h 1)
  unfold bound D J
  gcongr

def Bracket (g : ℝ → ℝ) (A : ℝ) := ∀ y ≥ exp A,
  S y + 112*y/(log y)^6 < g y ∧ g y < S y + 129*y/(log y)^6

def Error (f g : ℝ → ℝ) (A B : ℝ) := ∀ y ≥ exp A,
  |f y - g y| ≤ B*y/(log y)^6

def Y (f : ℝ → ℝ) (x : ℝ) := (log x)^6 / x^2 *
  (exp 1*x/log x * f (x/exp 1) - (f x)^2)

lemma merge {y : ℝ} (w : ℝ) (hy : 0 < log y) :
    S y + w*y/(log y)^6 = y*H (log y) w / (log y)^6 := by
  unfold S H
  field_simp

theorem transfer {f g : ℝ → ℝ} {A q x : ℝ}
    (hA : 0 < A) (hq : 0 ≤ q) (hg : Bracket g A)
    (hf : ∀ y > 0, 0 ≤ f y) (he : Error f g A (318+q))
    (hx : exp (A+1) ≤ x) :
    bound q (A+1) < Y f x := by
  have xp := lt_of_lt_of_le (exp_pos _) hx
  have ht : A+1 ≤ log x := by
    simpa using Real.log_le_log (exp_pos _) hx
  have xt : exp A ≤ x := Real.exp_le_exp.mpr (by linarith : A ≤ A+1) |>.trans hx
  have ep := exp_pos (1 : ℝ)
  have hy : exp A ≤ x/exp 1 := by
    rw [le_div_iff₀ ep, ← Real.exp_add]
    exact hx
  have ly : log (x/exp 1) = log x - 1 := by
    rw [Real.log_div xp.ne' ep.ne', Real.log_exp]
  have tp : 0 < log x := by linarith
  have vp : 0 < log x - 1 := by linarith
  have lo : x/exp 1 * H (log x - 1) (-206-q)/(log x - 1)^6 < f (x/exp 1) := by
    rw [← ly, ← merge _ (by linarith : 0 < log (x/exp 1))]
    have hb := (hg _ hy).1
    have hd := (abs_le.mp (he _ hy)).1
    simp only [div_eq_mul_inv] at hb hd ⊢
    linarith only [hb, hd]
  have hi : f x < x*H (log x) (447+q)/(log x)^6 := by
    rw [← merge _ tp]
    have hb := (hg _ xt).2
    have hd := (abs_le.mp (he _ xt)).2
    simp only [div_eq_mul_inv] at hb hd ⊢
    linarith only [hb, hd]
  apply lt_of_le_of_lt (mono hq (by linarith : 1 < A+1) ht)
  rw [← expand _ _ (by linarith : 1 < log x)]
  let low := x/exp 1 * H (log x - 1) (-206-q)/(log x - 1)^6
  let high := x*H (log x) (447+q)/(log x)^6
  calc
    _ = (log x)^6 / x^2 * (exp 1*x/log x * low - high^2) := by
      unfold low high
      field_simp
    _ < Y f x := by
      unfold Y
      exact mul_lt_mul_of_pos_left (sub_lt_sub
        (mul_lt_mul_of_pos_left lo (by positivity))
        (pow_lt_pow_left₀ hi (hf x xp) (by decide : (2:ℕ) ≠ 0))) (by positivity)

theorem benchmark {f g : ℝ → ℝ} {x : ℝ} (hg : Bracket g 4096)
    (hf : ∀ y > 0, 0 ≤ f y) (he : Error f g 4096 950)
    (hx : exp 4097 ≤ x) : 301/1000 < Y f x := by
  apply lt_trans _ (transfer (q := 632) (by norm_num) (by norm_num) hg hf
    (by norm_num; exact he) (by norm_num; exact hx))
  norm_num [bound, D, J]

theorem checks :
    1/5 < bound (1087-318) 4097 ∧ bound (1088-318) 4097 < 1/5 ∧
    0 < bound (1360-318) 4097 ∧ bound (1361-318) 4097 < 0 := by
  norm_num [bound, D, J]

#print axioms checks
#print axioms transfer
#print axioms benchmark
end Stability
