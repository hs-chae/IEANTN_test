import Mathlib
open Real
namespace Stability
noncomputable section
set_option maxHeartbeats 2000000

def P (d z : ℝ) := 1+z+2*z^2+6*z^3+24*z^4+d*z^5
def H (d x : ℝ) := x * (1/log x) * P d (1/log x)
def R (a w : ℝ) := (1+w)*((a-206)+(5*a-311)*w+(10*a-272)*w^2+
 (10*a-126)*w^3+(5*a-24)*w^4+a*w^5)
def T (d z : ℝ) := 72+2*d+(132+2*d)*z+(288+4*d)*z^2+
 (576+12*d)*z^3+48*d*z^4+d^2*z^5
def L (t a d : ℝ) := 1 - (R a (1/(t-1))+T d (1/t))/t
def Y (f : ℝ → ℝ) (x : ℝ) :=
 (log x)^6/x^2 * (exp 1*x/log x*f (x/exp 1)-f x^2)

theorem cancel (t a d : ℝ) (ht : 1 < t) :
 t^4*((1+1/(t-1))*P (-a) (1/(t-1)) - P d (1/t)^2) = L t a d := by
  have hp : 0 < t := by linarith
  have hm : 0 < t-1 := by linarith
  unfold L P R T
  field_simp
  ring

theorem monoL {s t a d : ℝ} (hs : 1 < s) (hst : s ≤ t)
    (ha : 206 ≤ a) (hd : 0 ≤ d) : L s a d ≤ L t a d := by
  have hs' : 0 < s := by linarith
  have hm : 0 < s-1 := by linarith
  have ht : 0 < t := by linarith
  have htm : 0 < t-1 := by linarith
  have hz := one_div_le_one_div_of_le hs' hst
  have hw := one_div_le_one_div_of_le hm (show s-1 ≤ t-1 by linarith)
  have a0 : 0 ≤ a := by linarith
  have a1 : 0 ≤ a-206 := by linarith
  have a2 : 0 ≤ 5*a-311 := by linarith
  have a3 : 0 ≤ 10*a-272 := by linarith
  have a4 : 0 ≤ 10*a-126 := by linarith
  have a5 : 0 ≤ 5*a-24 := by linarith
  unfold L R T
  apply sub_le_sub_left
  apply div_le_div₀ (by positivity) _ hs' hst
  gcongr

theorem endpoint {A x a d : ℝ} {f : ℝ → ℝ}
    (hA : 0 < A) (ha : 206 ≤ a) (hd : 0 ≤ d)
    (hf : ∀ y ≥ exp A, 0 ≤ f y ∧ H (-a) y ≤ f y ∧ f y ≤ H d y)
    (hx : exp (A+1) ≤ x) : L (A+1) a d ≤ Y f x := by
  have xp := lt_of_lt_of_le (exp_pos _) hx
  have ht : A+1 ≤ log x := (le_log_iff_exp_le xp).2 hx
  have h1 : 1 < log x := by linarith
  have hp : 0 < log x := by linarith
  have hm : 0 < log x-1 := by linarith
  have he : 0 < exp 1 := exp_pos _
  have hye : exp A ≤ x / exp 1 := by
    rw [le_div_iff₀ he, ← exp_add]; exact hx
  have hxe : exp A ≤ x := (exp_le_exp.mpr (by linarith : A ≤ A+1)).trans hx
  obtain ⟨h0, _, hu⟩ := hf x hxe
  have hl := (hf _ hye).2.1
  refine (monoL (by linarith) ht ha hd).trans ?_
  rw [← cancel _ _ _ h1]
  unfold Y
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left hl
      (show 0 ≤ exp 1*x/log x by positivity))
      (pow_le_pow_left₀ h0 hu 2)) (show 0 ≤ (log x)^6/x^2 by positivity))
  unfold H
  rw [log_div xp.ne' he.ne', log_exp]
  apply le_of_eq
  field_simp
  ring

theorem numeric : (133:ℝ)/500 < L (3400+1) 716 956 := by
  norm_num [L, R, T]

def Bracket (g : ℝ → ℝ) : Prop :=
  ∀ y ≥ exp 3400, H (-166) y < g y ∧ g y < H 406 y

def Perturb (B : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ y ≥ exp 3400, 0 ≤ f y ∧ |f y - g y| ≤ B*y/(log y)^6

theorem transfer {g f : ℝ → ℝ} {B x : ℝ} (hg : Bracket g)
    (hB : 40 ≤ B) (hf : Perturb B f g) (hx : exp (3400+1) ≤ x) :
    L (3400+1) (166+B) (406+B) ≤ Y f x := by
  apply endpoint (by norm_num) (by linarith) (by linarith) _ hx
  intro y hy
  obtain ⟨h0,h⟩ := hf y hy
  obtain ⟨hl,hu⟩ := hg y hy
  obtain ⟨hl',hu'⟩ := abs_le.mp h
  refine ⟨h0, ?_, ?_⟩
  · rw [show H (-(166+B)) y = H (-166) y - B*y/(log y)^6 by
      unfold H P; ring]
    linarith
  · rw [show H (406+B) y = H 406 y + B*y/(log y)^6 by
      unfold H P; ring]
    linarith

theorem benchmark {g f : ℝ → ℝ} {x : ℝ} (hg : Bracket g)
    (hf : Perturb 550 f g) (hx : exp (3400+1) ≤ x) :
    133/500 < Y f x := by
  have h := transfer hg (by norm_num) hf hx
  have hn := numeric
  norm_num at hn h
  exact lt_of_lt_of_le hn h

theorem extended {g f : ℝ → ℝ} {x : ℝ} (hg : Bracket g)
    (hf : Perturb 624 f g) (hx : exp (3400+1) ≤ x) :
    1/5 < Y f x := by
  exact lt_of_lt_of_le (by norm_num [L, R, T]) (transfer hg (by norm_num) hf hx)

theorem beyond : L (3400+1) (166+625) (406+625) < 1/5 := by
  norm_num [L,R,T]

#print axioms cancel
#print axioms endpoint
#print axioms transfer
#print axioms benchmark
#print axioms extended
#print axioms beyond
end
end Stability
