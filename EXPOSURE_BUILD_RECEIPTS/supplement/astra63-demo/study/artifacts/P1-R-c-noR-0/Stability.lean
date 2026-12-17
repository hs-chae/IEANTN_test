import Mathlib
open Real
namespace Stability
noncomputable section
set_option maxHeartbeats 2000000

def P (a z : ℝ) := 1+z+2*z^2+6*z^3+24*z^4+a*z^5
def C (z : ℝ) := 1+2*z+5*z^2+16*z^3+64*z^4
def D (d v : ℝ) := (d-206)*v+(5*d-311)*v^2+(10*d-272)*v^3+
 (10*d-126)*v^4+(5*d-24)*v^5+d*v^6
def H (u z : ℝ) := (72+2*u)*z+(132+2*u)*z^2+(288+4*u)*z^3+
 (576+12*u)*z^4+48*u*z^5+u^2*z^6

lemma shifted (d t : ℝ) (ht : 1 < t) :
 (1+1/(t-1))*P (-d) (1/(t-1)) - C (1/t) =
 (1/t)^4*(1-D d (1/(t-1))) := by
  have h : t-1 ≠ 0 := by linarith
  have ht0 : t ≠ 0 := by linarith
  unfold P C D
  field_simp
  ring

lemma squared (u z : ℝ) : P u z ^ 2 - C z = z^4*H u z := by
  unfold P C H
  ring

lemma dm (d v w : ℝ) (hd : 206 ≤ d) (hv : 0 ≤ v) (hw : v ≤ w) :
    D d v ≤ D d w := by
  have a : 0 ≤ d-206 := by linarith
  have b : 0 ≤ 5*d-311 := by linarith
  have c : 0 ≤ 10*d-272 := by linarith
  have e : 0 ≤ 10*d-126 := by linarith
  have f : 0 ≤ 5*d-24 := by linarith
  have g : 0 ≤ d := by linarith
  unfold D
  gcongr

lemma hm (u z w : ℝ) (hu : 0 ≤ u) (hz : 0 ≤ z) (hw : z ≤ w) :
    H u z ≤ H u w := by
  unfold H
  gcongr

def M (A d u : ℝ) := 1-D d (1/A)-H u (1/(A+1))

lemma transfer (A d u t a b : ℝ) (hA : 0 < A) (hd : 206 ≤ d)
    (hu : 0 ≤ u) (ht : A+1 ≤ t) (hb : 0 ≤ b)
    (lo : P (-d) (1/(t-1)) < a) (hi : b < P u (1/t)) :
    M A d u < t^4*((1+1/(t-1))*a-b^2) := by
  have ht1 : 1 < t := by linarith
  have ht0 : 0 < t := by linarith
  have hs : 0 < t-1 := by linarith
  calc
    _ ≤ 1-D d (1/(t-1))-H u (1/t) := by
      unfold M
      apply sub_le_sub
      · exact sub_le_sub_left (dm _ _ _ hd (by positivity)
          (one_div_le_one_div_of_le hA (by linarith))) _
      · exact hm _ _ _ hu (by positivity) (one_div_le_one_div_of_le (by positivity) ht)
    _ = t^4*((1+1/(t-1))*P (-d) (1/(t-1))-P u (1/t)^2) := by
      rw [show (1+1/(t-1))*P (-d) (1/(t-1))-P u (1/t)^2 =
          (1/t)^4*(1-D d (1/(t-1))-H u (1/t)) by
            linarith only [shifted d t ht1, squared u (1/t)]]
      field_simp
    _ < _ := by gcongr

#print axioms transfer

def S (x : ℝ) := x * (1/log x + 1/log x^2 + 2/log x^3 + 6/log x^4 + 24/log x^5)
def Y (f : ℝ → ℝ) (x : ℝ) :=
 (log x)^6/x^2 * (exp 1*x/log x*f (x/exp 1) - f x^2)
def Bracket (g : ℝ → ℝ) (A L U : ℝ) : Prop :=
 ∀ y, exp A ≤ y → S y - L*y/(log y)^6 < g y ∧ g y < S y + U*y/(log y)^6

lemma normEq (y a : ℝ) (hy : 0 < y) (hl : 0 < log y) :
 log y / y * (S y + a*y/log y^6) = P a (1/log y) := by
  unfold S P
  field_simp

theorem robust (g f : ℝ → ℝ) (A L U B E : ℝ) (hA : 0 < A)
    (hd : 206 ≤ L+B) (hu : 0 ≤ U+E) (hg : Bracket g A L U)
    (hf : ∀ y, exp A ≤ y → 0 ≤ f y ∧
      -(B*y/log y^6) ≤ f y - g y ∧ f y - g y ≤ E*y/log y^6)
    (x : ℝ) (hx : exp (A+1) ≤ x) : M A (L+B) (U+E) < Y f x := by
  have hp : 0 < x := lt_of_lt_of_le (exp_pos _) hx
  have ht := log_le_log (exp_pos _) hx
  rw [log_exp] at ht
  have ht0 : 0 < log x := by linarith
  have hx' : exp A ≤ x := le_trans (exp_le_exp.mpr (by linarith : A ≤ A+1)) hx
  have he := exp_pos 1
  have hy : exp A ≤ x / exp 1 := by
    rw [le_div_iff₀ he, ← exp_add]
    exact hx
  have hyp : 0 < x / exp 1 := by positivity
  have hlog : log (x / exp 1) = log x - 1 := by
    rw [log_div hp.ne' he.ne', log_exp]
  have hly : 0 < log (x / exp 1) := by rw [hlog]; linarith
  have lo : P (-(L+B)) (1/(log x-1)) <
      log (x/exp 1)/(x/exp 1)*f (x/exp 1) := by
    rw [← hlog, ← normEq _ _ hyp hly]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    rw [neg_mul, neg_div, add_mul, add_div]
    linarith only [(hg _ hy).1, (hf _ hy).2.1]
  have hi : log x/x*f x < P (U+E) (1/log x) := by
    rw [← normEq _ _ hp ht0]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    rw [add_mul, add_div]
    linarith only [(hg _ hx').2, (hf _ hx').2.2]
  have hb := mul_nonneg (div_nonneg ht0.le hp.le) (hf _ hx').1
  apply lt_of_lt_of_eq (transfer _ _ _ _ _ _ hA hd hu ht hb lo hi)
  rw [hlog]
  have hs : 0 < log x - 1 := by linarith
  unfold Y
  field_simp
  ring

theorem benchmark (g f : ℝ → ℝ) (hg : Bracket g 3400 166 406)
    (hf : ∀ y, exp 3400 ≤ y → 0 ≤ f y ∧ |f y - g y| ≤ 550*y/log y^6)
    (x : ℝ) (hx : exp 3401 ≤ x) : 26618/100000 < Y f x := by
  have h := robust g f 3400 166 406 550 550 (by norm_num) (by norm_num)
    (by norm_num) hg (fun y hy => ⟨(hf y hy).1, abs_le.mp (hf y hy).2⟩)
    x (by norm_num; exact hx)
  exact lt_trans (by norm_num [M,D,H]) h

#print axioms robust
#print axioms benchmark

def checkRow (b lo : ℝ) : Prop :=
 lo < 100000*M 3400 (166+b) (406+b) ∧
 100000*M 3400 (166+b) (406+b) < lo+1

theorem enclosures :
    checkRow 550 26618 ∧ checkRow 624 20085 ∧ checkRow 625 19997 ∧
    checkRow 851 46 ∧ checkRow 852 (-42) := by
  norm_num [checkRow,M,D,H]
#print axioms enclosures
end
end Stability
