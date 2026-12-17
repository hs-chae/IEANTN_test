import Mathlib
open Real
namespace Stability
noncomputable section
set_option maxHeartbeats 4000000

def Q (s : ℝ) := s^5+s^4+2*s^3+6*s^2+24*s
def H (a b k r : ℝ) :=
 (r+1)^5 / r^6 * (Q r-a-k*r) - (Q (r+1)+b+k*(r+1))^2 / (r+1)^6

def cost (a b k c z : ℝ) :=
 (a+2*b-140)*z + (11*a+12*b-1070)*z^2 +
 (55*a+32*b-3712)*z^3 + (165*a+56*b-7606)*z^4 +
 (330*a+102*b-11272)*z^5 + (462*a+b^2+68*b-12308)*z^6 +
 (462*a-9032)*z^7 + (330*a-4313)*z^8 +
 (165*a-1388)*z^9 + (55*a-270)*z^10 + (11*a-24)*z^11 + a*z^12 +
 k*(1+z)^11 +
 2*k*(1+z)*(1+6*z+16*z^2+28*z^3+51*z^4+(34+b)*z^5) +
 k^2*z^4*(1+z)^2 + c*(1+z)^6

lemma ident (a b k c r : ℝ) (hr : 0 < r) :
 (1+1/r)^6 * (H a b k r - c) = 1 - cost a b k c (1/r) := by
 unfold H Q cost
 field_simp
 ring

lemma mono {a b k c z w : ℝ} (ha : 140 ≤ a) (hb : 0 ≤ b)
 (hk : 0 ≤ k) (hc : 0 ≤ c) (hz : 0 ≤ z) (h : z ≤ w) :
 cost a b k c z ≤ cost a b k c w := by
 have ha' : 0 ≤ a := by linarith
 have hw : 0 ≤ w := hz.trans h
 unfold cost
 gcongr <;> first | positivity | linarith [sq_nonneg b]

theorem endpoint {a b k c A r : ℝ} (ha : 140 ≤ a) (hb : 0 ≤ b)
 (hk : 0 ≤ k) (hc : 0 ≤ c) (hA : 0 < A) (hr : A ≤ r)
 (he : c ≤ H a b k A) : c ≤ H a b k r := by
 have rp := hA.trans_le hr
 have h := mono ha hb hk hc (by positivity : 0 ≤ 1/r) (one_div_le_one_div_of_le hA hr)
 have hh := mul_nonneg (by positivity : 0 ≤ (1+1/A)^6) (sub_nonneg.mpr he)
 rw [ident a b k c A hA] at hh
 have hh' : 0 ≤ 1 - cost a b k c (1/r) := hh.trans (sub_le_sub_left h _)
 rw [← ident a b k c r rp] at hh'
 exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh' (by positivity))

#print axioms endpoint

def Y (f : ℝ → ℝ) (x : ℝ) :=
 (log x)^6 / x^2 * (exp 1*x/log x*f (x/exp 1) - f x ^ 2)
def F (f : ℝ → ℝ) (y : ℝ) := (log y)^6 / y * f y

lemma sub_lt_sub_of_lt_of_le {u v w z : ℝ} (h : u < v) (h2 : z ≤ w) : u - w < v - z := by linarith

theorem transfer {a b k c A x : ℝ} {f : ℝ → ℝ}
 (ha : 140 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) (hc : 0 ≤ c) (hA : 0 < A)
 (he : c ≤ H a b k A)
 (hf : ∀ y, exp A ≤ y → 0 ≤ f y)
 (band : ∀ y, exp A ≤ y →
  Q (log y)-a-k*log y < F f y ∧ F f y < Q (log y)+b+k*log y)
 (hx : exp (A+1) ≤ x) : c < Y f x := by
 have xp := (exp_pos _).trans_le hx
 have ht : A+1 ≤ log x := by simpa using Real.log_le_log (exp_pos _) hx
 have hr : A ≤ log x - 1 := by linarith
 have hp := hA.trans_le hr
 have tx : 0 < log x := by linarith
 have x1 : exp A ≤ x := le_trans (exp_le_exp.mpr (by linarith : A ≤ A+1)) hx
 have x2 : exp A ≤ x / exp 1 := by
   rw [le_div_iff₀ (exp_pos _), ← exp_add]
   exact hx
 have hl := (band _ x2).1
 rw [log_div xp.ne' (exp_pos _).ne', log_exp] at hl
 have hu := (band _ x1).2
 have fn : 0 ≤ F f x := mul_nonneg (by positivity) (hf x x1)
 have hsq := pow_le_pow_left₀ fn hu.le 2
 apply lt_of_le_of_lt (endpoint ha hb hk hc hA hr he)
 unfold H
 rw [sub_add_cancel]
 refine lt_of_lt_of_eq (sub_lt_sub_of_lt_of_le
   (mul_lt_mul_of_pos_left hl (by positivity : 0 < (log x)^5 / (log x - 1)^6))
   (div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ (log x)^6))) ?_
 unfold Y F
 rw [log_div xp.ne' (exp_pos _).ne', log_exp]
 field_simp

def Bracket (p : ℝ → ℝ) := ∀ y, exp 3400 ≤ y →
 Q (log y)-166 < F p y ∧ F p y < Q (log y)+406
def Budget (p f : ℝ → ℝ) (d k : ℝ) := ∀ y, exp 3400 ≤ y →
 |f y - p y| ≤ (d+k*log y)*y/(log y)^6

theorem robust {p f : ℝ → ℝ} {d k c x : ℝ} (hp : Bracket p)
 (hf : ∀ y, exp 3400 ≤ y → 0 ≤ f y)
 (hd : 0 ≤ d) (hk : 0 ≤ k) (hc : 0 ≤ c)
 (he : c ≤ H (166+d) (406+d) k 3400)
 (hb : Budget p f d k) (hx : exp 3401 ≤ x) : c < Y f x := by
 apply transfer (by linarith) (by linarith) hk hc (by norm_num) he hf _ (by norm_num; exact hx)
 intro y hy
 have yp := (exp_pos _).trans_le hy
 have lp : 0 < log y := by
   have h := log_le_log (exp_pos _) hy
   rw [log_exp] at h
   linarith
 have hh := mul_le_mul_of_nonneg_left (hb y hy) (by positivity : 0 ≤ (log y)^6/y)
 rw [show (log y)^6/y*((d+k*log y)*y/(log y)^6) = d+k*log y by field_simp,
     ← abs_of_nonneg (by positivity : 0 ≤ (log y)^6/y), ← abs_mul, mul_sub] at hh
 obtain ⟨hl, hu⟩ := abs_le.mp hh
 obtain ⟨h1,h2⟩ := hp y hy
 unfold F at *
 constructor <;> linarith

theorem benchmark {p f : ℝ → ℝ} {x : ℝ} (hp : Bracket p)
 (hf : ∀ y, exp 3400 ≤ y → 0 ≤ f y)
 (hb : Budget p f 550 0) (hx : exp 3401 ≤ x) : 26618/100000 < Y f x :=
 robust hp hf (by norm_num) (by norm_num) (by norm_num) (by norm_num [H,Q]) hb hx

#print axioms benchmark

def interval (d k lo hi : ℝ) : Prop :=
 lo/100000 < H (166+d) (406+d) k 3400 ∧
 H (166+d) (406+d) k 3400 < hi/100000

theorem checks :
 interval 550 0 26618 26619 ∧
 interval 624 0 20085 20086 ∧
 interval 625 0 19997 19998 ∧
 interval 550 (22/1000) 20013 20014 ∧
 interval 550 (23/1000) 19713 19714 ∧
 interval 851 0 46 47 ∧
 interval 852 0 (-42) (-41) := by norm_num [interval,H,Q]

#print axioms transfer
#print axioms robust
#print axioms checks
end
end Stability
