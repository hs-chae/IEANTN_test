import Mathlib

noncomputable section
namespace Stability
open Real

def P (b z : ℝ) := 1 + z + 2*z^2 + 6*z^3 + 24*z^4 + b*z^5
def R (a u : ℝ) := (-517-6*a)+(-583-15*a)*u+(-398-20*a)*u^2+
    (-150-15*a)*u^3+(-24-6*a)*u^4+(-a)*u^5
def B (b z : ℝ) := (132+2*b)+(288+4*b)*z+(576+12*b)*z^2+48*b*z^3+b^2*z^4
def H (a b t : ℝ) := t^4*((1+1/(t-1))*P a (1/(t-1)) - P b (1/t)^2)

set_option maxHeartbeats 2000000

lemma identity (a b t : ℝ) (ht : 1 < t) :
    H a b t = 1 - 1/t*(2*b-a-134+1/(t-1)*R a (1/(t-1))+1/t*B b (1/t)) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t-1 := by linarith
  unfold H P R B
  field_simp
  ring

lemma increasing {a b t T : ℝ} (ha : a ≤ -87) (hb : 0 ≤ b) (hc : 134 ≤ 2*b-a)
    (hT : 1 < T) (ht : T ≤ t) : H a b T ≤ H a b t := by
  rw [identity a b T hT, identity a b t (hT.trans_le ht)]
  have p : 0 < T := by linarith
  have q : 0 < T-1 := by linarith
  have p' : 0 < t := by linarith
  have q' : 0 < t-1 := by linarith
  have a0 : 0 ≤ 2*b-a-134 := by linarith
  have a1 : 0 ≤ -517-6*a := by linarith
  have a2 : 0 ≤ -583-15*a := by linarith
  have a3 : 0 ≤ -398-20*a := by linarith
  have a4 : 0 ≤ -150-15*a := by linarith
  have a5 : 0 ≤ -24-6*a := by linarith
  have a6 : 0 ≤ -a := by linarith
  unfold R B
  gcongr

theorem endpoint {a b t T x y w : ℝ} (ha : a ≤ -87) (hb : 0 ≤ b)
    (hc : 134 ≤ 2*b-a) (hT : 1 < T) (ht : T ≤ t)
    (hx : 0 < x) (hy : 0 ≤ y)
    (lo : x / exp 1 / (t-1) * P a (1/(t-1)) < w)
    (hi : y < x/t * P b (1/t)) :
    H a b T < t^6/x^2 * (exp 1*x/t*w - y^2) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t-1 := by linarith
  apply lt_of_le_of_lt (increasing ha hb hc hT ht)
  have hs : y^2 ≤ (x/t * P b (1/t))^2 := by gcongr
  calc
    H a b t = t^6/x^2 * (exp 1*x/t*(x / exp 1 / (t-1) * P a (1/(t-1))) -
          (x/t * P b (1/t))^2) := by
      unfold H
      field_simp
      ring
    _ < _ := by
      apply mul_lt_mul_of_pos_left _ (by positivity)
      have h := mul_lt_mul_of_pos_left lo (show 0 < exp 1*x/t by positivity)
      linarith only [h, hs]

def S (x : ℝ) := x * (1/log x + 1/log x^2 + 2/log x^3 + 6/log x^4 + 24/log x^5)

lemma change (x c : ℝ) :
    x/log x * P c (1/log x) = S x + c*x/log x^6 := by
  unfold S P
  simp only [div_eq_mul_inv]
  ring

def Y (f : ℝ → ℝ) (x : ℝ) :=
  log x ^ 6 / x^2 * (exp 1 * x / log x * f (x / exp 1) - f x ^ 2)

theorem transfer {f g : ℝ → ℝ} {A L U D E T : ℝ}
    (br : ∀ s, exp A ≤ s →
      S s + L*s/log s^6 < g s ∧ g s < S s + U*s/log s^6)
    (err : ∀ s, exp A ≤ s →
      -D*s/log s^6 ≤ f s - g s ∧ f s - g s ≤ E*s/log s^6)
    (nonneg : ∀ s, exp A ≤ s → 0 ≤ f s)
    (ha : L-D ≤ -87) (hb : 0 ≤ U+E) (hc : 134 ≤ 2*(U+E)-(L-D))
    (hT : 1 < T) (hA : A+1 ≤ T)
    (x : ℝ) (hx : exp T ≤ x) : H (L-D) (U+E) T < Y f x := by
  have xp := lt_of_lt_of_le (exp_pos T) hx
  have ht := (le_log_iff_exp_le xp).mpr hx
  have lx : log (x / exp 1) = log x - 1 := by
    rw [log_div xp.ne' (exp_pos _).ne', log_exp]
  have hx' : exp A ≤ x := (le_log_iff_exp_le xp).mp (by linarith)
  have hs : exp A ≤ x / exp 1 := by
    apply (le_log_iff_exp_le (by positivity)).mp
    linarith
  apply endpoint ha hb hc hT ht xp (nonneg x hx')
  · rw [← lx, change, sub_mul, sub_div]
    have h := (err _ hs).1
    rw [neg_mul, neg_div] at h
    linarith only [h, (br _ hs).1]
  · rw [change, add_mul, add_div]
    linarith only [(err x hx').2, (br x hx').2]

theorem benchmark {f primes : ℝ → ℝ}
    (br : ∀ s, exp 3400 ≤ s →
      S s + (-166)*s/log s^6 < primes s ∧ primes s < S s + 406*s/log s^6)
    (err : ∀ s, exp 3400 ≤ s → |f s - primes s| ≤ 550*s/log s^6)
    (nonneg : ∀ s, exp 3400 ≤ s → 0 ≤ f s)
    (x : ℝ) (hx : exp 3401 ≤ x) : 266182/1000000 < Y f x := by
  have h := transfer (D := 550) (E := 550) (f := f) br
    (fun s hs => by
      rw [neg_mul, neg_div]
      exact abs_le.mp (err s hs))
    nonneg (by norm_num) (by norm_num) (by norm_num)
    (T := 3401) (by norm_num) (by norm_num) x hx
  exact lt_trans (by norm_num [H, P]) h

#print axioms endpoint
#print axioms transfer
#print axioms benchmark
end Stability
