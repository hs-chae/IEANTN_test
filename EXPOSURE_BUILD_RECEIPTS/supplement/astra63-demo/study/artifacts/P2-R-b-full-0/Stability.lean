import Mathlib

noncomputable section
namespace Stability
open Real

def P (b u : ℝ) : ℝ := 1 + u + 2*u^2 + 6*u^3 + 24*u^4 + b*u^5
def Q (t : ℝ) : ℝ := t^4 + 2*t^3 + 5*t^2 + 16*t + 64
def C (a w : ℝ) : ℝ :=
  (a-206)*w + (5*a-311)*w^2 + (10*a-272)*w^3 +
  (10*a-126)*w^4 + (5*a-24)*w^5 + a*w^6
def D (b u : ℝ) : ℝ :=
  (2*b+72)*u + (2*b+132)*u^2 + (4*b+288)*u^3 +
  (12*b+576)*u^4 + 48*b*u^5 + b^2*u^6
def H (A a b : ℝ) := 1 - C a (1/A) - D b (1/(A+1))

theorem left (a s : ℝ) (hs : 0 < s) :
    (s+1)^5 * (1/s * P (-a) (1/s)) = Q (s+1) + 1 - C a (1/s) := by
  unfold P Q C
  field_simp
  ring

theorem right (b t : ℝ) (ht : 0 < t) :
    t^6 * (1/t * P b (1/t))^2 = Q t + D b (1/t) := by
  unfold P Q D
  field_simp
  ring

theorem transfer {A a b s y z : ℝ} (hA : 0 < A) (hs : A ≤ s)
    (ha : 206 ≤ a) (hb : 0 ≤ b)
    (hy : 1/s * P (-a) (1/s) < y)
    (hz : z < 1/(s+1) * P b (1/(s+1))) (hn : 0 ≤ z) :
    H A a b < (s+1)^5*y - (s+1)^6*z^2 := by
  have hp := hA.trans_le hs
  have ht : 0 < s+1 := by positivity
  have hc : C a (1/s) ≤ C a (1/A) := by
    have hw := one_div_le_one_div_of_le hA hs
    unfold C
    gcongr <;> linarith
  have hd : D b (1/(s+1)) ≤ D b (1/(A+1)) := by
    have hu := one_div_le_one_div_of_le (show 0 < A+1 by positivity)
      (add_le_add_left hs 1)
    unfold D
    gcongr
  have h1 := mul_lt_mul_of_pos_left hy (pow_pos ht 5)
  have h2 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hz hn (by decide : 2 ≠ 0))
    (pow_pos ht 6)
  rw [left a s hp] at h1
  rw [right b _ ht] at h2
  unfold H
  linarith only [h1,h2,hc,hd]

theorem test : (30103:ℝ)/100000 < H 4096 (950-112) (950+129) ∧
    (1:ℝ)/5 < H 4096 (1087-112) (1087+129) := by
  norm_num [H,C,D]

#print axioms transfer
#print axioms test

def S (x : ℝ) : ℝ :=
  x * (1/log x + 1/(log x)^2 + 2/(log x)^3 + 6/(log x)^4 + 24/(log x)^5)
def Y (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (log x)^6 / x^2 * ((exp 1*x/log x)*f (x/exp 1) - f x ^ 2)

lemma align {x : ℝ} (hx : 0 < x) (ht : 0 < log x) (b : ℝ) :
    (S x + b * x / (log x)^6) / x = 1/log x * P b (1/log x) := by
  unfold S P
  field_simp

theorem stability {A L U M N : ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (ha : 206 ≤ M-L) (hb : 0 ≤ N+U)
    (hg : ∀ x, exp A ≤ x →
      S x + L*x/(log x)^6 < g x ∧ g x < S x + U*x/(log x)^6)
    (hf : ∀ x, exp A ≤ x → 0 ≤ f x ∧
      -(M*x/(log x)^6) ≤ f x - g x ∧ f x - g x ≤ N*x/(log x)^6)
    {x : ℝ} (hx : exp (A+1) ≤ x) :
    H A (M-L) (N+U) < Y f x := by
  have xp := (exp_pos _).trans_le hx
  have xe := (exp_le_exp.mpr (show A ≤ A+1 by linarith)).trans hx
  have yp : 0 < x / exp 1 := by positivity
  have ye : exp A ≤ x / exp 1 := by
    rw [le_div_iff₀ (exp_pos _), ← exp_add]
    exact hx
  have hs : A ≤ log (x / exp 1) := (le_log_iff_exp_le yp).mpr ye
  have ht : 0 < log x := hA.trans_le ((le_log_iff_exp_le xp).mpr xe)
  have eq : log (x/exp 1) + 1 = log x := by
    rw [log_div xp.ne' (exp_pos _).ne', log_exp]
    ring
  have lo : 1/log (x/exp 1) * P (-(M-L)) (1/log (x/exp 1)) <
      f (x/exp 1) / (x/exp 1) := by
    rw [← align yp (hA.trans_le hs)]
    apply div_lt_div_of_pos_right _ yp
    rw [neg_sub, sub_mul, sub_div]
    linarith only [(hg _ ye).1, (hf _ ye).2.1]
  have hi : f x / x < 1/(log (x/exp 1)+1) * P (N+U) (1/(log (x/exp 1)+1)) := by
    rw [eq, ← align xp ht]
    apply div_lt_div_of_pos_right _ xp
    rw [add_mul, add_div]
    linarith only [(hg _ xe).2, (hf _ xe).2.2]
  have h := transfer hA hs ha hb lo hi (div_nonneg (hf _ xe).1 xp.le)
  rw [eq] at h
  refine h.trans_eq ?_
  unfold Y
  field_simp

theorem benchmark {f primeCount : ℝ → ℝ}
    (hprimeCount : ∀ x, exp 4096 ≤ x →
      S x + 112*x/(log x)^6 < primeCount x ∧ primeCount x < S x + 129*x/(log x)^6)
    (hn : ∀ x, 0 < x → 0 ≤ f x)
    (he : ∀ x, exp 4096 ≤ x → |f x - primeCount x| ≤ 950*x/(log x)^6)
    {x : ℝ} (hx : exp 4097 ≤ x) :
    (30103:ℝ)/100000 < Y f x := by
  refine test.1.trans (stability (by norm_num) (by norm_num) (by norm_num) hprimeCount ?_ ?_)
  · intro y hy
    exact ⟨hn y ((exp_pos _).trans_le hy), abs_le.mp (he y hy)⟩
  · norm_num
    exact hx

#print axioms stability
#print axioms benchmark
end Stability
