import Mathlib

namespace Stability
noncomputable section
def P (v : ℝ) := 1 + v + 2*v^2 + 6*v^3 + 24*v^4
def G (a u : ℝ) :=
  (a-206)+(6*a-517)*u+(15*a-583)*u^2+(20*a-398)*u^3+
  (15*a-150)*u^4+(6*a-24)*u^5+a*u^6
def H (b z : ℝ) :=
  72+2*b+(132+2*b)*z+(288+4*b)*z^2+(576+12*b)*z^3+48*b*z^4+b^2*z^5
def B (t a b : ℝ) := 1-1/t*(G a (1/(t-1))+H b (1/t))

set_option maxHeartbeats 2000000

theorem identity (a b t : ℝ) (ht : 1 < t) :
    (1+1/(t-1))*(P (1/(t-1))-a*(1/(t-1))^5) -
    (P (1/t)+b*(1/t)^5)^2 = (1/t)^4 * B t a b := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t-1 := by linarith
  unfold B G H P
  field_simp
  ring

theorem endpoint {T t a b : ℝ} (hT : 1 < T) (ht : T ≤ t)
    (ha : 206 ≤ a) (hb : 0 ≤ b) : B T a b ≤ B t a b := by
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < t := by linarith
  have hT1 : 0 < T-1 := by linarith
  have ht1 : 0 < t-1 := by linarith
  have hz := one_div_le_one_div_of_le hT0 ht
  have hu := one_div_le_one_div_of_le hT1 (sub_le_sub_right ht 1)
  have ha0 : 0 ≤ a := by linarith
  have h1 : 0 ≤ a-206 := by linarith
  have h2 : 0 ≤ 6*a-517 := by linarith
  have h3 : 0 ≤ 15*a-583 := by linarith
  have h4 : 0 ≤ 20*a-398 := by linarith
  have h5 : 0 ≤ 15*a-150 := by linarith
  have h6 : 0 ≤ 6*a-24 := by linarith
  unfold B G H
  apply sub_le_sub_left
  gcongr

theorem transfer {T t a b n m : ℝ} (hT : 1 < T) (ht : T ≤ t)
    (ha : 206 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (lo : (1+1/(t-1))*(P (1/(t-1))-a*(1/(t-1))^5) ≤ n)
    (hi : m ≤ P (1/t)+b*(1/t)^5) :
    B T a b ≤ (n-m^2)/(1/t)^4 := by
  have ht0 : 0 < t := by linarith
  refine (endpoint hT ht ha hb).trans ?_
  apply (le_div_iff₀ (by positivity : 0 < (1/t)^4)).mpr
  rw [mul_comm, ← identity a b t (lt_of_lt_of_le hT ht)]
  exact sub_le_sub lo (pow_le_pow_left₀ hm hi 2)

theorem benchmark {t n m : ℝ} (ht : 4097 ≤ t) (hm : 0 ≤ m)
    (lo : (1+1/(t-1))*(P (1/(t-1))-838*(1/(t-1))^5) ≤ n)
    (hi : m ≤ P (1/t)+1079*(1/t)^5) :
    301034/1000000 < (n-m^2)/(1/t)^4 := by
  refine lt_of_lt_of_le ?_ (transfer (by norm_num : (1:ℝ) < 4097) ht
    (by norm_num : (206:ℝ) ≤ 838) (by norm_num : (0:ℝ) ≤ 1079) hm lo hi)
  norm_num [B,G,H]

open Real

def S (y : ℝ) := y * (1/log y) * P (1/log y)

theorem robust (p f : ℝ → ℝ)
    (br : ∀ y, exp 4096 ≤ y →
      S y + 112*y/(log y)^6 < p y ∧ p y < S y + 129*y/(log y)^6)
    (err : ∀ y, exp 4096 ≤ y → |f y - p y| ≤ 950*y/(log y)^6)
    (nn : ∀ y, 0 ≤ f y) (x : ℝ) (hx : exp 4097 ≤ x) :
    301034/1000000 < (log x)^6/x^2 *
      (exp 1*x/log x*f (x/exp 1) - f x ^ 2) := by
  have xp := lt_of_lt_of_le (exp_pos _) hx
  have ep := exp_pos (1:ℝ)
  have ht : 4097 ≤ log x := (le_log_iff_exp_le xp).mpr hx
  have tp : 0 < log x := by linarith
  have tp' : 0 < log x - 1 := by linarith
  have hx0 : exp 4096 ≤ x := (le_log_iff_exp_le xp).mp (by linarith)
  have ly : log (x/exp 1) = log x - 1 := by
    rw [log_div xp.ne' ep.ne', log_exp]
  have hy : exp 4096 ≤ x/exp 1 := by
    apply (le_log_iff_exp_le (div_pos xp ep)).mp
    rw [ly]; linarith
  have L : S (x/exp 1) - 838*(x/exp 1)/(log (x/exp 1))^6 ≤ f (x/exp 1) := by
    have hh := (br _ hy).1
    have he := (abs_le.mp (err _ hy)).1
    simp only [div_eq_mul_inv] at he hh ⊢
    linarith only [hh, he]
  have U : f x ≤ S x + 1079*x/(log x)^6 := by
    have hh := (br _ hx0).2
    have he := (abs_le.mp (err _ hx0)).2
    simp only [div_eq_mul_inv] at he hh ⊢
    linarith only [hh, he]
  unfold S at L U
  rw [ly] at L
  have E : (log x)^6/x^2 * (exp 1*x/log x*f (x/exp 1) - f x ^ 2) =
      (log x*exp 1/x*f (x/exp 1) - (log x/x*f x)^2)/(1/log x)^4 := by
    field_simp
  rw [E]
  apply benchmark ht (mul_nonneg (by positivity) (nn x))
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left L
      (by positivity : 0 ≤ log x*exp 1/x))
    field_simp
    ring
  · refine le_trans (mul_le_mul_of_nonneg_left U
      (by positivity : 0 ≤ log x/x)) (le_of_eq ?_)
    field_simp

theorem tests :
    (301034 < 10^6 * B 4097 (950-112) (129+950) ∧ 10^6 * B 4097 (950-112) (129+950) < 301035) ∧
    (200651 < 10^6 * B 4097 (1087-112) (129+1087) ∧ 10^6 * B 4097 (1087-112) (129+1087) < 200652) ∧
    (199919 < 10^6 * B 4097 (1088-112) (129+1088) ∧ 10^6 * B 4097 (1088-112) (129+1088) < 199920) ∧
    (619 < 10^6 * B 4097 (1360-112) (129+1360) ∧ 10^6 * B 4097 (1360-112) (129+1360) < 620) ∧
    (-114 < 10^6 * B 4097 (1361-112) (129+1361) ∧ 10^6 * B 4097 (1361-112) (129+1361) < -113) ∧
    B 4097 (1105-129) (112+1105) < 1/5 ∧
    B 4097 (1378-129) (112+1378) < 0 := by
  norm_num [B,G,H]

#print axioms tests
#print axioms transfer
#print axioms benchmark
#print axioms robust
end
end Stability
