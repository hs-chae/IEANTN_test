import Mathlib

open Real
namespace Stability
noncomputable section

def P (a s : ℝ) := (s^5+s^4+2*s^3+6*s^2+24*s+a)/s^6

def L (i u : ℝ) :=
  i*u+(719+5*i)*u^2+(1788+10*i)*u^3+(1934+10*i)*u^4+
  (1006+5*i)*u^5+(206+i)*u^6

def G (M z : ℝ) :=
  (72+2*M)*z+(132+2*M)*z^2+(288+4*M)*z^3+
  (576+12*M)*z^4+48*M*z^5+M^2*z^6

def B (i M c d t : ℝ) :=
  let u := 1/(t-1)
  let z := 1/t
  1-L i u-G M z-c*(1+u)^5-
    2*d*(1+z+2*z^2+6*z^3+24*z^4+M*z^5)-d^2*z^4

theorem exactBound (i M c d t : ℝ) (ht : 1 < t) :
    t^5*P (-206-i-c*(t-1)) (t-1) - t^6*P (M+d*t) t ^ 2 =
    B i M c d t := by
  have h : 0 < t-1 := by linarith
  have h' : 0 < t := by linarith
  unfold P B L G
  dsimp only
  field_simp
  ring

theorem mono {i M c d s t : ℝ} (hi : 0 ≤ i) (hM : 0 ≤ M)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : 1 < s) (hst : s ≤ t) :
    B i M c d s ≤ B i M c d t := by
  have hs' : 0 < s-1 := by linarith
  have ht' : 0 < t-1 := by linarith
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  unfold B L G
  dsimp only
  gcongr

def Y (f : ℝ → ℝ) (x : ℝ) :=
  (log x)^6/x^2 * (exp 1*x/log x * f (x/exp 1) - (f x)^2)

theorem transfer {i M c d A x : ℝ} {f : ℝ → ℝ}
    (hi : 0 ≤ i) (hM : 0 ≤ M) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hA : 0 < A) (hx : exp (A+1) ≤ x)
    (hf : 0 ≤ f x)
    (env : ∀ y : ℝ, exp A ≤ y →
      P (-206-i-c*log y) (log y) < f y/y ∧ f y/y < P (M+d*log y) (log y)) :
    B i M c d (A+1) < Y f x := by
  have xpos := lt_of_lt_of_le (exp_pos _) hx
  have tA : A+1 ≤ log x := by rw [← exp_le_exp, exp_log xpos]; exact hx
  have ht : 1 < log x := by linarith
  have ht0 : 0 < log x := by linarith
  have ep := exp_pos (1:ℝ)
  have h1 := (env (x/exp 1) (by
    rw [le_div_iff₀ ep, ← exp_add]; exact hx)).1
  rw [log_div xpos.ne' ep.ne', log_exp] at h1
  have h2 := (env x (by exact (exp_le_exp.mpr (by linarith : A ≤ A+1)).trans hx)).2
  apply lt_of_le_of_lt (mono hi hM hc hd (by linarith) tA)
  rw [← exactBound i M c d _ ht]
  have hsq := pow_lt_pow_left₀ h2 (div_nonneg hf xpos.le) (by decide : (2:ℕ) ≠ 0)
  unfold Y
  calc
    _ < (log x)^5*(f (x/exp 1)/(x/exp 1)) - (log x)^6*(f x/x)^2 :=
      sub_lt_sub (mul_lt_mul_of_pos_left h1 (by positivity))
        (mul_lt_mul_of_pos_left hsq (by positivity))
    _ = _ := by field_simp

def Bracket (g : ℝ → ℝ) : Prop :=
  ∀ y : ℝ, exp 4096 ≤ y →
    y*P 0 (log y) + 112*y/(log y)^6 < g y ∧
    g y < y*P 0 (log y) + 129*y/(log y)^6

theorem budget {g f : ℝ → ℝ} {r x : ℝ}
    (hg : Bracket g) (hr : 318 ≤ r)
    (err : ∀ y : ℝ, exp 4096 ≤ y → |f y-g y| ≤ r*y/(log y)^6)
    (hf : 0 ≤ f x) (hx : exp 4097 ≤ x) :
    B (r-318) (129+r) 0 0 4097 < Y f x := by
  have add : (4096:ℝ)+1 = 4097 := by norm_num
  rw [← add] at hx ⊢
  apply transfer (by linarith) (by linarith) le_rfl le_rfl (by norm_num) hx hf
  intro y hy
  have hp := lt_of_lt_of_le (exp_pos _) hy
  obtain ⟨lo, up⟩ := hg y hy
  obtain ⟨a,b⟩ := abs_le.mp (err y hy)
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  unfold P at *
  simp only [div_eq_mul_inv] at lo up a b ⊢
  constructor <;> linarith only [lo, up, a, b]

theorem benchmark {g f : ℝ → ℝ}
    (hg : Bracket g)
    (err : ∀ y : ℝ, exp 4096 ≤ y → |f y-g y| ≤ 950*y/(log y)^6)
    (hf : ∀ y, 0 ≤ f y) (x : ℝ) (hx : exp 4097 ≤ x) :
    301034597/1000000000 < Y f x := by
  apply lt_trans _ (budget hg (by norm_num : (318:ℝ) ≤ 950) err (hf x) hx)
  norm_num [B, L, G]

#print axioms transfer
#print axioms budget
#print axioms benchmark
end
end Stability
