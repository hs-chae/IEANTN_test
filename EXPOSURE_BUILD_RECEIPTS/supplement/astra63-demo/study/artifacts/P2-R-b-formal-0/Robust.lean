import Mathlib
set_option maxHeartbeats 4000000
noncomputable section
open Real
namespace Robust
def R (s a : ℝ) : ℝ := s^5+s^4+2*s^3+6*s^2+24*s+a
def P (x a : ℝ) : ℝ := x*R (log x) a/(log x)^6
def F (t d a : ℝ) : ℝ := t^5*R (t-1) d/(t-1)^6 - R t a ^2/t^6
def Y (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (log x)^6/x^2 * (exp 1*x/log x*f (x/exp 1) - f x ^2)
def loss (t d a : ℝ) : ℝ :=
    (-206-d)/(t-1)^1 +
    (-311-5*d)/(t-1)^2 +
    (-272-10*d)/(t-1)^3 +
    (-126-10*d)/(t-1)^4 +
    (-24-5*d)/(t-1)^5 +
    (-d)/(t-1)^6 +
    (72+2*a)/t^1 +
    (132+2*a)/t^2 +
    (288+4*a)/t^3 +
    (576+12*a)/t^4 +
    (48*a)/t^5 +
    (a^2)/t^6
theorem identityF (t d a : ℝ) (h : 1 < t) :
    F t d a = 1 - loss t d a := by
  have ht : 0 < t := by linarith
  have hu : 0 < t-1 := by linarith
  unfold F R loss
  field_simp
  ring

theorem endpoint {T t d a : ℝ} (hT : 1 < T) (ht : T ≤ t)
    (hd : d ≤ -206) (ha : 0 ≤ a) : F T d a ≤ F t d a := by
  rw [identityF T d a hT, identityF t d a (lt_of_lt_of_le hT ht)]
  apply sub_le_sub_left
  have h : 0 < T-1 := by linarith
  have h' : 0 < T := by linarith
  unfold loss
  have e0 : (-206-d)/(t-1)^1 ≤ (-206-d)/(T-1)^1 :=
    div_le_div_of_nonneg_left (by nlinarith) (by positivity) (by gcongr)
  have e1 : (-311-5*d)/(t-1)^2 ≤ (-311-5*d)/(T-1)^2 :=
    div_le_div_of_nonneg_left (by nlinarith) (by positivity) (by gcongr)
  have e2 : (-272-10*d)/(t-1)^3 ≤ (-272-10*d)/(T-1)^3 :=
    div_le_div_of_nonneg_left (by nlinarith) (by positivity) (by gcongr)
  have e3 : (-126-10*d)/(t-1)^4 ≤ (-126-10*d)/(T-1)^4 :=
    div_le_div_of_nonneg_left (by nlinarith) (by positivity) (by gcongr)
  have e4 : (-24-5*d)/(t-1)^5 ≤ (-24-5*d)/(T-1)^5 :=
    div_le_div_of_nonneg_left (by nlinarith) (by positivity) (by gcongr)
  have e5 : (-d)/(t-1)^6 ≤ (-d)/(T-1)^6 :=
    div_le_div_of_nonneg_left (by nlinarith) (by positivity) (by gcongr)
  have e6 : (72+2*a)/t^1 ≤ (72+2*a)/T^1 :=
    div_le_div_of_nonneg_left (by nlinarith) (by positivity) (by gcongr)
  have e7 : (132+2*a)/t^2 ≤ (132+2*a)/T^2 :=
    div_le_div_of_nonneg_left (by nlinarith) (by positivity) (by gcongr)
  have e8 : (288+4*a)/t^3 ≤ (288+4*a)/T^3 :=
    div_le_div_of_nonneg_left (by nlinarith) (by positivity) (by gcongr)
  have e9 : (576+12*a)/t^4 ≤ (576+12*a)/T^4 :=
    div_le_div_of_nonneg_left (by nlinarith) (by positivity) (by gcongr)
  have e10 : (48*a)/t^5 ≤ (48*a)/T^5 :=
    div_le_div_of_nonneg_left (by nlinarith) (by positivity) (by gcongr)
  have e11 : (a^2)/t^6 ≤ (a^2)/T^6 :=
    div_le_div_of_nonneg_left (by nlinarith) (by positivity) (by gcongr)
  exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add e0 e1) e2) e3) e4) e5) e6) e7) e8) e9) e10) e11)

theorem transfer {x d a : ℝ} {f : ℝ → ℝ} (hx : 0 < x) (ht : 1 < log x)
    (hf : 0 ≤ f x) (hl : P (x/exp 1) d < f (x/exp 1))
    (hu : f x < P x a) : F (log x) d a < Y f x := by
  have hp : 0 < log x := by linarith
  have hm : 0 < log x - 1 := by linarith
  have hs : f x ^ 2 < P x a ^ 2 := by nlinarith
  unfold Y
  calc
    _ = (log x)^6/x^2 * (exp 1*x/log x*P (x/exp 1) d - P x a ^2) := by
      unfold P F
      rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp]
      field_simp
    _ < _ := mul_lt_mul_of_pos_left
      (sub_lt_sub (mul_lt_mul_of_pos_left hl (by positivity)) hs) (by positivity)

theorem robust {p f : ℝ → ℝ} {A T L H B : ℝ}
    (bracket : ∀ y : ℝ, exp A ≤ y → P y L < p y ∧ p y < P y H)
    (err : ∀ y : ℝ, exp A ≤ y → |f y - p y| ≤ B*y/(log y)^6)
    (nonneg : ∀ y, 0 ≤ f y)
    (hT : 1 < T) (hA : A+1 ≤ T) (hd : L-B ≤ -206) (ha : 0 ≤ H+B)
    {x : ℝ} (hx : exp T ≤ x) : F T (L-B) (H+B) < Y f x := by
  have xp : 0 < x := lt_of_lt_of_le (exp_pos _) hx
  have tx : T ≤ log x := (Real.le_log_iff_exp_le xp).mpr hx
  have h1 : exp A ≤ x := (Real.le_log_iff_exp_le xp).mp (by linarith)
  have h2 : exp A ≤ x/exp 1 := by
    rw [le_div_iff₀ (exp_pos _), ← Real.exp_add]
    exact le_trans (Real.exp_le_exp.mpr hA) hx
  refine lt_of_le_of_lt (endpoint hT tx hd ha)
    (transfer xp (lt_of_lt_of_le hT tx) (nonneg _) ?_ ?_)
  · have he := (abs_le.mp (err _ h2)).1
    have hp := (bracket _ h2).1
    unfold P at hp ⊢
    unfold R at hp ⊢
    simp only [div_eq_mul_inv] at he hp ⊢
    linarith
  · have he := (abs_le.mp (err _ h1)).2
    have hp := (bracket _ h1).2
    unfold P at hp ⊢
    unfold R at hp ⊢
    simp only [div_eq_mul_inv] at he hp ⊢
    linarith

theorem benchmark {p f : ℝ → ℝ}
    (bracket : ∀ y : ℝ, exp 4096 ≤ y → P y 112 < p y ∧ p y < P y 129)
    (err : ∀ y : ℝ, exp 4096 ≤ y → |f y - p y| ≤ 950*y/(log y)^6)
    (nonneg : ∀ y, 0 ≤ f y)
    {x : ℝ} (hx : exp 4097 ≤ x) : 301/1000 < Y f x := by
  have bound := robust bracket err nonneg (T := 4097)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx
  exact lt_trans (by norm_num [F, R]) bound
#print axioms robust
#print axioms benchmark
end Robust

