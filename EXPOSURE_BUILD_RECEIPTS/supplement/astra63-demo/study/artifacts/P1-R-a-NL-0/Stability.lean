import Mathlib

open Real
namespace Stability
noncomputable section
set_option maxHeartbeats 3000000

def model (x t u : ℝ) :=
  x * (1/t + 1/t^2 + 2/t^3 + 6/t^4 + 24/t^5 + u/t^6)

def D (L w : ℝ) :=
  (L-206)*w+(5*L-311)*w^2+(10*L-272)*w^3+
    (10*L-126)*w^4+(5*L-24)*w^5+L*w^6

def Q (U z : ℝ) :=
  (72+2*U)*z+(132+2*U)*z^2+(288+4*U)*z^3+
    (576+12*U)*z^4+48*U*z^5+U^2*z^6

def score (A L U : ℝ) := 1-D L (1/A)-Q U (1/(A+1))

theorem decreasing {A a L U : ℝ} (ha : 0 < A) (h : A ≤ a)
    (hl : 206 ≤ L) (hu : 0 ≤ U) : score A L U ≤ score a L U := by
  have hp : 0 < a := ha.trans_le h
  have hw := one_div_le_one_div_of_le ha h
  have hz := one_div_le_one_div_of_le (show 0 < A+1 by positivity)
    (add_le_add_left h 1)
  have l0 : 0 ≤ L := by linarith
  have l1 : 0 ≤ L-206 := by linarith
  have l2 : 0 ≤ 5*L-311 := by linarith
  have l3 : 0 ≤ 10*L-272 := by linarith
  have l4 : 0 ≤ 10*L-126 := by linarith
  have l5 : 0 ≤ 5*L-24 := by linarith
  unfold score D Q
  gcongr

theorem identity {x t e : ℝ} (L U : ℝ) (hx : 0 < x) (he : 0 < e)
    (ht : 1 < t) :
    score (t-1) L U =
      t^6/x^2 * (e*x/t * model (x/e) (t-1) (-L) - (model x t U)^2) := by
  have h : 0 < t - 1 := by linarith
  have h' : 0 < t := by linarith
  unfold score D Q model
  rw [sub_add_cancel]
  field_simp
  ring

#print axioms decreasing
#print axioms identity

def Y (f : ℝ → ℝ) (x : ℝ) :=
  (log x)^6/x^2 * (exp 1*x/log x * f (x/exp 1) - (f x)^2)

theorem endpoint {A L U : ℝ} (ha : 0 < A) (hl : 206 ≤ L) (hu : 0 ≤ U)
    (f : ℝ → ℝ)
    (box : ∀ y, exp A ≤ y → 0 ≤ f y ∧ model y (log y) (-L) ≤ f y ∧
      f y ≤ model y (log y) U)
    {x : ℝ} (hx : exp (A+1) ≤ x) : score A L U ≤ Y f x := by
  have xp : 0 < x := (exp_pos _).trans_le hx
  have ht : A+1 ≤ log x := (le_log_iff_exp_le xp).mpr hx
  have ht' : 1 < log x := by linarith
  have hx' : exp A ≤ x := (le_log_iff_exp_le xp).mp (by linarith)
  have hy : exp A ≤ x/exp 1 := (le_div_iff₀ (exp_pos _)).mpr
    (by rw [← exp_add]; exact hx)
  have hfy := (box _ hy).2.1
  rw [log_div xp.ne' (exp_pos _).ne', log_exp] at hfy
  obtain ⟨hf, _, hfx⟩ := box _ hx'
  have htp : 0 < log x := by linarith
  refine (decreasing ha (show A ≤ log x - 1 by linarith) hl hu).trans ?_
  rw [identity L U xp (exp_pos 1) ht']
  unfold Y
  gcongr

theorem transfer {A l u B : ℝ} (ha : 0 < A) (hl : 206 ≤ l+B) (hu : 0 ≤ u+B)
    (p f : ℝ → ℝ)
    (bracket : ∀ y, exp A ≤ y →
      model y (log y) (-l) < p y ∧ p y < model y (log y) u)
    (budget : ∀ y, exp A ≤ y → 0 ≤ f y ∧ |f y-p y| ≤ B*y/(log y)^6)
    {x : ℝ} (hx : exp (A+1) ≤ x) : score A (l+B) (u+B) ≤ Y f x := by
  refine endpoint ha hl hu f ?_ hx
  intro y hy
  obtain ⟨hf, he⟩ := budget _ hy
  obtain ⟨lo, hi⟩ := bracket _ hy
  obtain ⟨em, ep⟩ := abs_le.mp he
  unfold model at *
  refine ⟨hf, ?_, ?_⟩ <;> simp only [div_eq_mul_inv] at * <;> linarith

theorem benchmark {p f : ℝ → ℝ}
    (bracket : ∀ y, exp 3400 ≤ y →
      model y (log y) (-166) < p y ∧ p y < model y (log y) 406)
    (budget : ∀ y, exp 3400 ≤ y → 0 ≤ f y ∧ |f y-p y| ≤ 550*y/(log y)^6)
    {x : ℝ} (hx : exp 3401 ≤ x) : 26618/100000 < Y f x := by
  have h := transfer (A:=3400) (l:=166) (u:=406) (B:=550)
    (by norm_num) (by norm_num) (by norm_num) p f bracket budget
    (x:=x) (by norm_num; exact hx)
  exact lt_of_lt_of_le (by norm_num [score,D,Q]) h

#print axioms endpoint
#print axioms transfer
#print axioms benchmark
end
end Stability
