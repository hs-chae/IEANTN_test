import Mathlib

noncomputable section
namespace Stability
open Real
set_option maxHeartbeats 2000000

def P (z : ℝ) := 1 + z + 2*z^2 + 6*z^3 + 24*z^4

def D (L r : ℝ) :=
  (6*L-517)*r + (15*L-583)*r^2 + (20*L-398)*r^3 +
  (15*L-150)*r^4 + (6*L-24)*r^5 + L*r^6

def C (L U q r : ℝ) :=
  (L+2*U-134) + D L r + 132*q + 288*q^2 + 576*q^3 +
  2*U*(q+2*q^2+6*q^3+24*q^4) + U^2*q^5

def H (L U t : ℝ) := 1 - (1/t)*C L U (1/t) (1/(t-1))

lemma shifted (L q r : ℝ) (hr : 0 < r) (e : q = r/(1+r)) :
    (1+r)*(P r-L*r^5) = 1+2*q+5*q^2+16*q^3+65*q^4+q^5*(206-L-D L r) := by
  subst q
  unfold P D
  field_simp
  ring

lemma identity (L U t : ℝ) (ht : 1 < t) :
    ((1+1/(t-1))*(P (1/(t-1))-L*(1/(t-1))^5) -
      (P (1/t)+U*(1/t)^5)^2)/(1/t)^4 = H L U t := by
  have ht' : 0 < t := by linarith
  have h : 0 < t-1 := by linarith
  have hr : 0 < 1/(t-1) := by positivity
  have e : 1/t = (1/(t-1))/(1+1/(t-1)) := by field_simp; ring
  rw [shifted L _ _ hr e]
  unfold H C P
  field_simp
  ring

lemma mono (L U T t : ℝ) (hl : 87 ≤ L) (hu : 24 ≤ U)
    (hT : 1 < T) (ht : T ≤ t) : H L U T ≤ H L U t := by
  have p : 0 < t := by linarith
  have p' : 0 < T := by linarith
  have a : 0 < T-1 := by linarith
  have a' : 0 < t-1 := by linarith
  have l : 0 ≤ L := by linarith
  have u : 0 ≤ U := by linarith
  have c0 : 0 ≤ L+2*U-134 := by linarith
  have c1 : 0 ≤ 6*L-517 := by linarith
  have c2 : 0 ≤ 15*L-583 := by linarith
  have c3 : 0 ≤ 20*L-398 := by linarith
  have c4 : 0 ≤ 15*L-150 := by linarith
  have c5 : 0 ≤ 6*L-24 := by linarith
  unfold H C D
  gcongr

theorem transfer (L U T t a b : ℝ) (hl : 87 ≤ L) (hu : 24 ≤ U)
    (hT : 1 < T) (ht : T ≤ t) (ha : P (1/(t-1))-L*(1/(t-1))^5 < a)
    (hb : b ≤ P (1/t)+U*(1/t)^5) (hz : 0 ≤ b) :
    H L U T < ((1+1/(t-1))*a-b^2)/(1/t)^4 := by
  have p : 0 < t := by linarith
  have a' : 0 < t-1 := by linarith
  apply lt_of_le_of_lt (mono L U T t hl hu hT ht)
  rw [← identity L U t (by linarith)]
  apply div_lt_div_of_pos_right _ (by positivity)
  have h1 := mul_lt_mul_of_pos_left ha (show 0 < 1+1/(t-1) by positivity)
  have h2 := pow_le_pow_left₀ hz hb 2
  linarith only [h1, h2]

theorem endpoint : (26618 : ℝ)/100000 < H 716 956 3401 := by
  norm_num [H,C,D]

def S (x : ℝ) := x*(1/log x + 1/(log x)^2 + 2/(log x)^3 +
                         6/(log x)^4 + 24/(log x)^5)

def Y (f : ℝ → ℝ) (x : ℝ) := (log x)^6/x^2 *
    ((exp 1*x/log x)*f (x/exp 1) - f x ^ 2)

def bracket (g : ℝ → ℝ) : Prop := ∀ x : ℝ, exp 3400 ≤ x →
    S x - 166*x/(log x)^6 < g x ∧ g x < S x + 406*x/(log x)^6

lemma normalize (f g : ℝ → ℝ) (b : ℝ) (hg : bracket g)
    (he : ∀ z : ℝ, exp 3400 ≤ z → |f z - g z| ≤ b*z/(log z)^6)
    (z : ℝ) (hz : exp 3400 ≤ z) :
    P (1/log z)-(166+b)*(1/log z)^5 < log z*f z/z ∧
    log z*f z/z < P (1/log z)+(406+b)*(1/log z)^5 := by
  have p := lt_of_lt_of_le (exp_pos _) hz
  have l : 0 < log z := by
    have h := log_le_log (exp_pos _) hz
    rw [log_exp] at h
    linarith
  obtain ⟨h1,h2⟩ := hg z hz
  obtain ⟨h3,h4⟩ := abs_le.mp (he z hz)
  have lo : S z - (166+b)*z/(log z)^6 < f z := by
    rw [add_mul, add_div]
    linarith
  have hi : f z < S z + (406+b)*z/(log z)^6 := by
    rw [add_mul, add_div]
    linarith
  have hlo := mul_lt_mul_of_pos_left lo (div_pos l p)
  have hhi := mul_lt_mul_of_pos_left hi (div_pos l p)
  unfold S at hlo hhi
  unfold P
  constructor
  · convert hlo using 1 <;> first | rfl | field_simp
  · convert hhi using 1 <;> first | rfl | field_simp

theorem robust (f g : ℝ → ℝ) (b : ℝ) (hb : 0 ≤ b) (hg : bracket g)
    (hf : ∀ z : ℝ, 0 < z → 0 ≤ f z)
    (he : ∀ z : ℝ, exp 3400 ≤ z → |f z - g z| ≤ b*z/(log z)^6)
    (x : ℝ) (hx : exp 3401 ≤ x) :
    H (166+b) (406+b) 3401 < Y f x := by
  have p := lt_of_lt_of_le (exp_pos _) hx
  have t := log_le_log (exp_pos _) hx
  rw [log_exp] at t
  have e := exp_pos 1
  have z := div_pos p e
  have a : log (x/exp 1) = log x-1 := by
    rw [log_div p.ne' e.ne', log_exp]
  have hz : exp 3400 ≤ x/exp 1 := by
    rw [← log_le_log_iff (exp_pos _) z, log_exp, a]
    linarith
  have hx' : exp 3400 ≤ x := by
    rw [← log_le_log_iff (exp_pos _) p, log_exp]
    linarith
  have lo := (normalize f g b hg he _ hz).1
  rw [a] at lo
  have hi := (normalize f g b hg he _ hx').2
  have l : 0 < log x := by linarith
  have m : 0 < log x - 1 := by linarith
  have u := transfer (166+b) (406+b) 3401 (log x) _ _
    (by linarith) (by linarith) (by norm_num) t lo hi.le
    (div_nonneg (mul_nonneg l.le (hf x p)) p.le)
  apply lt_of_lt_of_eq u
  unfold Y
  field_simp
  ring

theorem benchmark (f g : ℝ → ℝ) (hg : bracket g)
    (hf : ∀ z : ℝ, 0 < z → 0 ≤ f z)
    (he : ∀ z : ℝ, exp 3400 ≤ z → |f z - g z| ≤ 550*z/(log z)^6)
    (x : ℝ) (hx : exp 3401 ≤ x) :
    (26618 : ℝ)/100000 < Y f x := by
  have h := robust f g 550 (by norm_num) hg hf he x hx
  norm_num at h
  exact endpoint.trans h

theorem tests :
    H 716 956 3401 =
    (159086239570099032583030161628759013425621 : ℝ) /
    597658778023155461158642322704000000000000 ∧
    1/5 < H 790 1030 3401 ∧ H 791 1031 3401 < 1/5 ∧
    0 < H 1017 1257 3401 ∧ H 1018 1258 3401 < 0 ∧
    206/1000 < H 716 956 3401 -
      (1/50)*((1+1/3400)^5 + 2*(P (1/3401)+956*(1/3401)^5)) -
      (1/50)^2*(1/3401)^4 := by
  norm_num [H,C,D,P]

#print axioms tests
#print axioms transfer
#print axioms robust
#print axioms benchmark
end Stability
