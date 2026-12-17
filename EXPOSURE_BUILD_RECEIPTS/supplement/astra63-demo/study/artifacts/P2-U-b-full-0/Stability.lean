import Mathlib

open Real
noncomputable section
namespace Stability

def Q (c z : ℝ) := 1+z+2*z^2+6*z^3+24*z^4+c*z^5
def D (d v : ℝ) := (d-206)*v+(d-141)*v^2+(d-92)*v^3+
  (d-54)*v^4+(d-24)*v^5+d*v^6
def B (b u : ℝ) := 132+2*b+(288+4*b)*u+(576+12*b)*u^2+48*b*u^3+b^2*u^4
def H (d b t : ℝ) :=
  1 - ((d+2*b-134)*(1/t)+(1/t)^2*(D d (t/(t-1))+B b (1/t)))

set_option maxHeartbeats 800000 in
lemma exactH (d b t : ℝ) (ht : 1 < t) :
    H d b t = t^4*(t/(t-1)*Q (-d) (1/(t-1)) - Q b (1/t)^2) := by
  have hp : 0 < t := by linarith
  have hm : 0 < t-1 := by linarith
  unfold H D B Q
  field_simp
  ring

lemma Hmono {d b T t : ℝ} (hd : 206 ≤ d) (hb : 0 ≤ b)
    (hT : 1 < T) (ht : T ≤ t) : H d b T ≤ H d b t := by
  have h : 0 < T := by linarith
  have h' : 0 < t := by linarith
  have a : 0 < t-1 := by linarith
  have a' : 0 < T-1 := by linarith
  have hv : t/(t-1) ≤ T/(T-1) := by
    rw [div_le_div_iff₀ a a']
    nlinarith
  have hu : 1/t ≤ 1/T := one_div_le_one_div_of_le h ht
  have c : 0 ≤ d+2*b-134 := by linarith
  have c1 : 0 ≤ d-206 := by linarith
  have c2 : 0 ≤ d-141 := by linarith
  have c3 : 0 ≤ d-92 := by linarith
  have c4 : 0 ≤ d-54 := by linarith
  have c5 : 0 ≤ d-24 := by linarith
  have c6 : 0 ≤ d := by linarith
  unfold H D B
  gcongr

def Y (f : ℝ → ℝ) (x : ℝ) :=
  log x ^ 6 / x^2 * (exp 1 * x / log x * f (x / exp 1) - f x ^ 2)

def S (x : ℝ) := x * (1/log x + 1/log x^2 + 2/log x^3 + 6/log x^4 + 24/log x^5)

lemma norm {x : ℝ} (c : ℝ) (hx : 0 < x) (ht : 0 < log x) :
    log x / x * (S x + c * x / log x^6) = Q c (1/log x) := by
  unfold S Q
  field_simp

theorem interval {d b T : ℝ} {f : ℝ → ℝ} (hd : 206 ≤ d) (hb : 0 ≤ b)
    (hT : 1 < T)
    (hf : ∀ x, exp (T-1) ≤ x → 0 ≤ f x ∧
      S x + (-d)*x/log x^6 ≤ f x ∧ f x ≤ S x + b*x/log x^6)
    {x : ℝ} (hx : exp T ≤ x) : H d b T ≤ Y f x := by
  have xp := lt_of_lt_of_le (exp_pos _) hx
  have ht := (le_log_iff_exp_le xp).2 hx
  have h : 1 < log x := lt_of_lt_of_le hT ht
  have tp : 0 < log x := by linarith
  have tm : 0 < log x-1 := by linarith
  have ep := exp_pos 1
  have yp : 0 < x/exp 1 := by positivity
  have ly : log (x/exp 1) = log x-1 := by rw [log_div xp.ne' ep.ne', log_exp]
  obtain ⟨hn, _, hi⟩ := hf x (le_trans (exp_le_exp.mpr (by linarith)) hx)
  have lo := (hf (x/exp 1) (by rw [exp_sub]; gcongr)).2.1
  have hi' := mul_le_mul_of_nonneg_left hi (show 0 ≤ log x/x by positivity)
  rw [norm b xp tp] at hi'
  have lo' := mul_le_mul_of_nonneg_left lo
    (show 0 ≤ log (x/exp 1)/(x/exp 1) by rw [ly]; positivity)
  rw [norm (-d) yp (by rw [ly]; exact tm), ly] at lo'
  refine (Hmono hd hb hT ht).trans ?_
  rw [exactH d b _ h]
  calc
    _ ≤ log x ^ 4 * (log x/(log x-1) * ((log x-1)/(x/exp 1)*f (x/exp 1)) -
        (log x/x*f x)^2) := by
      have z : 0 ≤ log x/x*f x := by positivity
      exact mul_le_mul_of_nonneg_left (sub_le_sub
        (mul_le_mul_of_nonneg_left lo' (by positivity))
        (pow_le_pow_left₀ z hi' 2)) (by positivity)
    _ = Y f x := by
      unfold Y
      field_simp
end Stability

namespace Stability
def primes (x : ℝ) : ℝ :=
  (((Finset.range (⌊x⌋₊+1)).filter Nat.Prime).card : ℝ)

def Bracket (p : ℝ → ℝ) (A L U : ℝ) : Prop :=
  ∀ x, exp A ≤ x →
    S x + L*x/log x^6 < p x ∧ p x < S x + U*x/log x^6

def Perturbs (f p : ℝ → ℝ) (A r : ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ ∀ x, exp A ≤ x → |f x - p x| ≤ r*x/log x^6

theorem transfer {p f : ℝ → ℝ} {A L U r d b : ℝ}
    (hp : Bracket p A L U) (hf : Perturbs f p A r)
    (hA : 0 < A) (hd : 206 ≤ d) (hb : 0 ≤ b)
    (hl : r-L ≤ d) (hu : U+r ≤ b)
    {x : ℝ} (hx : exp (A+1) ≤ x) : H d b (A+1) ≤ Y f x := by
  refine interval hd hb (by linarith : 1 < A+1) ?_ hx
  intro y hy
  rw [add_sub_cancel_right] at hy
  have yp := lt_of_lt_of_le (exp_pos _) hy
  have w : 0 ≤ y / log y ^ 6 := by positivity
  obtain ⟨pl,pu⟩ := hp y hy
  obtain ⟨fl,fu⟩ := abs_le.mp (hf.2 y hy)
  refine ⟨hf.1 y, ?_, ?_⟩
  all_goals simp only [mul_div_assoc] at pl pu fl fu ⊢
  · linarith only [fl, pl, mul_le_mul_of_nonneg_right hl w]
  · linarith only [fu, pu, mul_le_mul_of_nonneg_right hu w]

theorem checks :
    (0.301 < H 838 1079 4097 ∧ H 838 1079 4097 < 0.302) ∧
    (0.2006 < H 975 1216 4097 ∧ H 975 1216 4097 < 0.2007) ∧
    (0.1999 < H 976 1217 4097 ∧ H 976 1217 4097 < 0.2000) ∧
    (0.0006 < H 1248 1489 4097 ∧ H 1248 1489 4097 < 0.0007) ∧
    (-0.0002 < H 1249 1490 4097 ∧ H 1249 1490 4097 < -0.0001) := by
  norm_num [H,D,B]

theorem benchmark (hp : Bracket primes 4096 112 129)
    {f : ℝ → ℝ} (hf : Perturbs f primes 4096 950)
    {x : ℝ} (hx : exp 4097 ≤ x) : 0.301 < Y f x := by
  apply lt_of_lt_of_le checks.1.1
  rw [show (4097 : ℝ) = 4096+1 by norm_num] at hx ⊢
  exact transfer hp hf (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hx

theorem larger (hp : Bracket primes 4096 112 129)
    {f : ℝ → ℝ} {r : ℝ} (hf : Perturbs f primes 4096 r) (hr : r ≤ 1087)
    {x : ℝ} (hx : exp 4097 ≤ x) : 1/5 < Y f x := by
  apply lt_of_lt_of_le (lt_trans (by norm_num : (1:ℝ)/5 < 0.2006) checks.2.1.1)
  rw [show (4097 : ℝ) = 4096+1 by norm_num] at hx ⊢
  exact transfer hp hf (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) hx

#print axioms Stability.interval
#print axioms Stability.transfer
#print axioms Stability.checks
#print axioms Stability.benchmark
#print axioms Stability.larger
end Stability
