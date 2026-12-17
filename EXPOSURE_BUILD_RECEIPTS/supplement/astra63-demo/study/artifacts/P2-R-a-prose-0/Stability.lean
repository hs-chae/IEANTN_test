import Mathlib

namespace Stability
noncomputable section

def p (s c : ℝ) := s^5 + s^4 + 2*s^3 + 6*s^2 + 24*s + c

def H (s a b : ℝ) :=
  (s+1)^5 * p s (-a) / s^6 - p (s+1) b ^ 2 / (s+1)^6

def loss (s a b : ℝ) :=
  (a+2*b-134)/(s+1) +
  (6*a+2*b-385)/(s+1)^2 +
  (21*a+4*b-812)/(s+1)^3 +
  (56*a+12*b-1505)/(s+1)^4 +
  (126*a+48*b-3610)/(s+1)^5 +
  (252*a+b^2-5861)/(s+1)^6 +
  ((462*a-9032)/s + (330*a-4313)/s^2 + (165*a-1388)/s^3 +
   (55*a-270)/s^4 + (11*a-24)/s^5 + a/s^6)/(s+1)^6

set_option maxHeartbeats 3000000

theorem expand {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    H s a b = 1 - loss s a b := by
  unfold H loss p
  field_simp
  ring

theorem endpoint {s d a b : ℝ} (hd : 0 < d) (hs : d ≤ s)
    (ha : 100 ≤ a) (hb : 100 ≤ b) : H d a b ≤ H s a b := by
  rw [expand hd, expand (hd.trans_le hs)]
  apply sub_le_sub_left
  have h1 : 0 ≤ a+2*b-134 := by linarith
  have h2 : 0 ≤ 6*a+2*b-385 := by linarith
  have h3 : 0 ≤ 21*a+4*b-812 := by linarith
  have h4 : 0 ≤ 56*a+12*b-1505 := by linarith
  have h5 : 0 ≤ 126*a+48*b-3610 := by linarith
  have h6 : 0 ≤ 252*a+b^2-5861 := by linarith [sq_nonneg b]
  have h7 : 0 ≤ 462*a-9032 := by linarith
  have h8 : 0 ≤ 330*a-4313 := by linarith
  have h9 : 0 ≤ 165*a-1388 := by linarith
  have h10 : 0 ≤ 55*a-270 := by linarith
  have h11 : 0 ≤ 11*a-24 := by linarith
  have ha' : 0 ≤ a := by linarith
  have hs' := hd.trans_le hs
  unfold loss
  gcongr

-- z is the positive shift factor; no transcendental facts needed.
theorem transfer {x z s d a b u v : ℝ} (hx : 0 < x) (hz : 0 < z)
    (hd : 0 < d) (hs : d ≤ s) (ha : 100 ≤ a) (hb : 100 ≤ b)
    (hu : x/z * p s (-a) / s^6 < u)
    (hv : 0 ≤ v) (hv' : v ≤ x * p (s+1) b / (s+1)^6) :
    H d a b < (s+1)^6/x^2 * (z*x/(s+1)*u - v^2) := by
  have hs' := hd.trans_le hs
  apply lt_of_le_of_lt (endpoint hd hs ha hb)
  calc
    H s a b = (s+1)^6/x^2 *
        (z*x/(s+1)*(x/z * p s (-a) / s^6) - (x * p (s+1) b / (s+1)^6)^2) := by
      unfold H
      field_simp
    _ < _ := by
      apply mul_lt_mul_of_pos_left _ (by positivity)
      exact lt_of_lt_of_le (sub_lt_sub_right (mul_lt_mul_of_pos_left hu (by positivity)) _)
        (sub_le_sub_left (pow_le_pow_left₀ hv hv' 2) _)

#print axioms endpoint
#print axioms transfer
end
end Stability

namespace Stability
open Real

noncomputable def P (c y : ℝ) := y * p (log y) c / (log y)^6

theorem benchmark (g f : ℝ → ℝ)
    (bracket : ∀ y, exp 4096 ≤ y → P 112 y < g y ∧ g y < P 129 y)
    (nn : ∀ y, exp 4096 ≤ y → 0 ≤ f y)
    (err : ∀ y, exp 4096 ≤ y → |f y - g y| ≤ 950*y/(log y)^6)
    {x : ℝ} (hx : exp 4097 ≤ x) :
    (301034597 : ℝ)/1000000000 <
      (log x)^6/x^2 * (exp 1*x/log x*f (x/exp 1) - f x^2) := by
  have xp := (exp_pos _).trans_le hx
  have xd : exp 4096 ≤ x := le_trans (exp_le_exp.mpr (by norm_num)) hx
  have yd : exp 4096 ≤ x/exp 1 := by
    apply (le_div_iff₀ (exp_pos _)).mpr
    rw [← exp_add, show (4096:ℝ) + 1 = 4097 by norm_num]
    exact hx
  have ly : log (x/exp 1) = log x - 1 := by
    rw [log_div xp.ne' (exp_pos _).ne', log_exp]
  have ds : 4096 ≤ log x - 1 := by
    linarith [((le_log_iff_exp_le xp).mpr hx)]
  have step := transfer (x := x) (z := exp 1) (d := 4096)
    (s := log x - 1) (a := 838) (b := 1079) (u := f (x/exp 1)) (v := f x)
    xp (exp_pos _) (by norm_num) ds (by norm_num) (by norm_num)
  rw [sub_add_cancel] at step
  have hu := (bracket _ yd).1
  have eu := (abs_le.mp (err _ yd)).1
  unfold P at hu
  rw [ly] at hu eu
  have hv := (bracket _ xd).2
  unfold P at hv
  have ev := (abs_le.mp (err _ xd)).2
  apply lt_trans (b := H 4096 838 1079)
  · norm_num [H, p]
  refine step ?_ (nn _ xd) ?_
  · unfold p at *
    simp only [div_eq_mul_inv] at hu eu ⊢
    ring_nf at hu eu ⊢
    linarith only [hu, eu]
  · unfold p at *
    simp only [div_eq_mul_inv] at hv ev ⊢
    ring_nf at hv ev ⊢
    linarith only [hv, ev]

#print axioms benchmark
end Stability
