import Mathlib

open Real
namespace Stability
set_option maxHeartbeats 3000000

def P (z b : ℝ) := z^5 + z^4 + 2*z^3 + 6*z^2 + 24*z + b
noncomputable def M (y b : ℝ) := y * P (log y) b / (log y)^6
noncomputable def Y (f : ℝ → ℝ) (x : ℝ) :=
  (log x)^6 / x^2 * (exp 1*x/log x * f (x/exp 1) - f x^2)

theorem poly {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hb : a ≤ 1/3) :
    (1-3*a)*(s^6*(s+1)^6) <
    (s+1)^11 * P s (117-a*s) - s^6 * P (s+1) (124+a*(s+1)) ^ 2 := by
  have hn : 0 ≤ 1-3*a := by linarith
  apply sub_pos.mp
  apply pos_of_mul_pos_right (a := (9:ℝ)) _ (by norm_num)
  calc
    _ = 6*s^11 + 7524*s^10 + 54852*s^9 + 178238*s^8 + 332464*s^7 +
        380651*s^6 + 566784*s^5 + 385812*s^4 + 186072*s^3 + 60312*s^2 +
        11796*s + 1053 +
        (1-3*a)*(21*s^11+162*s^10+579*s^9+1330*s^8+2588*s^7+
        2326*s^6+990*s^5+495*s^4+165*s^3+33*s^2+3*s) +
        3*a*(1-3*a)*s^6*(s+1)^2 := by unfold P; ring
    _ > 0 := by positivity

theorem transfer {A a : ℝ} (hA : 0 < A) (ha : 0 ≤ a) (hb : a ≤ 1/3)
    {f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y)
    (band : ∀ y ≥ exp A, M y (117-a*log y) ≤ f y ∧ f y ≤ M y (124+a*log y))
    {x : ℝ} (hx : exp (A+1) ≤ x) : 1-3*a < Y f x := by
  have hx0 := lt_of_lt_of_le (exp_pos _) hx
  have he := exp_pos 1
  have ht := (le_log_iff_exp_le hx0).mpr hx
  have hxl : exp A ≤ x := (le_log_iff_exp_le hx0).mp (by linarith)
  have hxl' : exp A ≤ x/exp 1 := (le_div_iff₀ he).mpr (by rwa [← exp_add])
  have lo := (band _ hxl').1
  have up := (band _ hxl).2
  have hs : 0 < log x - 1 := by linarith
  have ht0 : 0 < log x := by linarith
  have hp := poly hs ha hb
  rw [sub_add_cancel] at hp
  unfold M at lo up
  rw [log_div hx0.ne' he.ne', log_exp] at lo
  unfold Y
  calc
    _ < ((log x)^11 * P (log x - 1) (117-a*(log x-1)) -
        (log x-1)^6 * P (log x) (124+a*log x)^2) /
        ((log x-1)^6*(log x)^6) := (lt_div_iff₀ (by positivity)).mpr hp
    _ = (log x)^6/x^2 * (exp 1*x/log x *
        (x/exp 1*P (log x-1) (117-a*(log x-1))/(log x-1)^6) -
        (x*P (log x) (124+a*log x)/(log x)^6)^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sub_le_sub (mul_le_mul_of_nonneg_left lo (by positivity))
        (pow_le_pow_left₀ (hf x) up 2)) (by positivity)

theorem robust {A a : ℝ} (hA : 0 < A) (ha : 0 ≤ a) (hb : a ≤ 1/3)
    {p f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y)
    (bracket : ∀ y ≥ exp A, M y 112 < p y ∧ p y < M y 129)
    (err : ∀ y ≥ exp A, |f y - p y| ≤ (a*log y-5)*y/(log y)^6)
    {x : ℝ} (hx : exp (A+1) ≤ x) : 1-3*a < Y f x := by
  apply transfer hA ha hb hf _ hx
  intro y hy
  obtain ⟨l,u⟩ := bracket y hy
  obtain ⟨v,w⟩ := abs_le.mp (err y hy)
  unfold M P at *
  simp only [div_eq_mul_inv] at *
  constructor <;> linarith only [l,u,v,w]

theorem benchmark {p f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y)
    (bracket : ∀ y ≥ exp 4096, M y 112 < p y ∧ p y < M y 129)
    (err : ∀ y ≥ exp 4096, |f y - p y| ≤ 950*y/(log y)^6)
    {x : ℝ} (hx : exp 4097 ≤ x) : 1231/4096 < Y f x := by
  have h := robust (A := 4096) (a := 955/4096) (by norm_num) (by norm_num)
    (by norm_num) hf bracket
  have he : ∀ y ≥ exp 4096, |f y-p y| ≤ (955/4096*log y-5)*y/(log y)^6 := by
    intro y hy
    have hy0 := lt_of_lt_of_le (exp_pos _) hy
    have hl := (le_log_iff_exp_le hy0).mpr hy
    exact le_trans (err y hy) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hy0.le) (by positivity))
  convert h he (x := x) (by norm_num; exact hx) using 1
  norm_num

#print axioms poly
#print axioms transfer
#print axioms robust
#print axioms benchmark
end Stability
