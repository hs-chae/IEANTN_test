import Mathlib

noncomputable section
namespace Stability
open Real

def P (z : ℝ) := 1+z+2*z^2+6*z^3+24*z^4
def H (b w : ℝ) := b-134+(6*b-517)*w+(15*b-583)*w^2+(20*b-398)*w^3+
 (15*b-150)*w^4+(6*b-24)*w^5+b*w^6
def M (a b t : ℝ) :=
 let z := 1/t
 1-z*(H b (1/(t-1))+2*a*P z+132*z+288*z^2+576*z^3+a^2*z^5)

set_option maxHeartbeats 2000000

theorem cancel (a b t : ℝ) (ht : 1 < t) :
 M a b t = t^4*((1+1/(t-1))*(P (1/(t-1))-b*(1/(t-1))^5) -
 (P (1/t)+a*(1/t)^5)^2) := by
 have hp : 0 < t := by linarith
 have hq : 0 < t-1 := by linarith
 unfold M H P
 dsimp only
 field_simp
 ring

theorem inc (a b T t : ℝ) (ha : 0 ≤ a) (hb : 166 ≤ b)
 (hT : 1 < T) (h : T ≤ t) : M a b T ≤ M a b t := by
 have h1 : 0 < T-1 := by linarith
 have h2 : 0 < t-1 := by linarith
 have h3 : 0 < T := by linarith
 have h4 : 0 < t := by linarith
 have h5 : 0 ≤ b := by linarith
 have h6 : 0 ≤ b-134 := by linarith
 have h7 : 0 ≤ 6*b-517 := by linarith
 have h8 : 0 ≤ 15*b-583 := by linarith
 have h9 : 0 ≤ 20*b-398 := by linarith
 have h10 : 0 ≤ 15*b-150 := by linarith
 have h11 : 0 ≤ 6*b-24 := by linarith
 unfold M P H
 dsimp only
 gcongr

def F (f : ℝ → ℝ) (s : ℝ) := s * f (exp s) / exp s
def Y (f : ℝ → ℝ) (x : ℝ) :=
 (log x)^6/x^2*((exp 1*x/log x)*f (x/exp 1)-f x^2)

theorem exactY (f : ℝ → ℝ) (t : ℝ) (ht : 1 < t) :
 Y f (exp t) = t^4*((1+1/(t-1))*F f (t-1)-(F f t)^2) := by
 have hp : 0 < t := by linarith
 have hq : 0 < t-1 := by linarith
 unfold Y F
 rw [log_exp, exp_sub]
 field_simp
 ring

def S (x : ℝ) := x / log x * P (1 / log x)
def Bracket (p : ℝ → ℝ) (A L U : ℝ) :=
 ∀ x : ℝ, exp A ≤ x →
 S x - L*x/(log x)^6 < p x ∧ p x < S x + U*x/(log x)^6
def Budget (p f : ℝ → ℝ) (A D : ℝ) :=
 ∀ x : ℝ, exp A ≤ x → |f x - p x| ≤ D*x/(log x)^6

variable {p f : ℝ → ℝ} {A L U T D x : ℝ}

theorem transfer (hp : Bracket p A L U) (hf : Budget p f A D)
 (s : ℝ) (hs : 0 < s) (h : A ≤ s) :
 P (1/s)-(L+D)*(1/s)^5 < F f s ∧ F f s < P (1/s)+(U+D)*(1/s)^5 := by
 have hb := hp (exp s) (exp_le_exp.mpr h)
 have he := abs_le.mp (hf (exp s) (exp_le_exp.mpr h))
 unfold S at hb
 rw [log_exp] at hb he
 have hlo : exp s/s * P (1/s)-(L+D)*exp s/s^6 < f (exp s) := by
   rw [add_mul, add_div]
   linarith
 have hhi : f (exp s) < exp s/s * P (1/s)+(U+D)*exp s/s^6 := by
   rw [add_mul, add_div]
   linarith
 unfold F
 constructor
 · convert div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlo hs) (exp_pos s) using 1
   · rfl
   · field_simp
 · convert div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hhi hs) (exp_pos s) using 1
   · rfl
   · field_simp

theorem robust (hp : Bracket p A L U) (hf : Budget p f A D)
 (hn : ∀ y, 0 ≤ f y) (ha : 0 ≤ U+D) (hb : 166 ≤ L+D)
 (hA : 0 < A) (hT : A+1 ≤ T) (hx : exp T ≤ x) :
 M (U+D) (L+D) T < Y f x := by
 obtain ⟨t,rfl⟩ : ∃ t, exp t = x := ⟨log x, exp_log (lt_of_lt_of_le (exp_pos T) hx)⟩
 have ht := exp_le_exp.mp hx
 have ht1 : 1 < t := by linarith
 have ht2 : 0 < t-1 := by linarith
 have ht3 : 0 < t := by linarith
 have h1 := (transfer hp hf (t-1) ht2 (by linarith)).1
 have h2 := (transfer hp hf t ht3 (by linarith)).2
 have h3 : 0 ≤ F f t := by
   unfold F
   have := hn (exp t)
   positivity
 refine lt_of_le_of_lt (inc _ _ _ _ ha hb (by linarith) ht) ?_
 rw [cancel _ _ _ ht1, exactY _ _ ht1]
 exact mul_lt_mul_of_pos_left
   (sub_lt_sub (mul_lt_mul_of_pos_left h1 (by positivity))
     (pow_lt_pow_left₀ h2 h3 (by decide))) (by positivity)

theorem benchmark (hp : Bracket p 3400 166 406) (hf : Budget p f 3400 550)
 (hn : ∀ y, 0 ≤ f y) (hx : exp 3401 ≤ x) :
 0.26618238 < Y f x := by
 refine lt_trans ?_ (robust hp hf hn (by norm_num) (by norm_num)
   (by norm_num) (by norm_num) hx)
 norm_num [M, H, P]

def testM (d : ℝ) := M (406+d) (166+d) 3401

theorem tests :
    testM 550 < 0.26618239 ∧
    0.2 < testM 624.969 ∧ testM 624.970 < 0.2 ∧
    0 < testM 851.525 ∧ testM 851.526 < 0 := by
  norm_num [testM, M, H, P]

#print axioms robust
#print axioms benchmark
#print axioms tests
end Stability
