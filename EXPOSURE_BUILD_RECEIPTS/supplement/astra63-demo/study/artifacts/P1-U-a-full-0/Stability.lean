import Mathlib
open Real
namespace Stability
noncomputable section
set_option maxHeartbeats 2000000
def P (u : ℝ) := 1+u+2*u^2+6*u^3+24*u^4
def D (t m n : ℝ) := t^4*((1+1/(t-1))*(P (1/(t-1))-m*(1/(t-1))^5)
  - (P (1/t)+n*(1/t)^5)^2)
def H (m w : ℝ) := (6*m-517)+(15*m-583)*w+(20*m-398)*w^2+
   (15*m-150)*w^3+(6*m-24)*w^4+m*w^5
def J (n u : ℝ) := 132+288*u+576*u^2+2*n*(1+2*u+6*u^2+24*u^3)+n^2*u^4
def loss (m n u w : ℝ) := (m+2*n-134)*u+u^2*((1+w)*H m w+J n u)

theorem expansion (t m n : ℝ) (ht : 1 < t) :
    D t m n = 1 - loss m n (1/t) (1/(t-1)) := by
  have h : 0 < t-1 := by linarith
  have ht' : 0 < t := by linarith
  unfold D loss H J P
  field_simp
  ring

theorem transfer (t T m n : ℝ) (hT : 1 < T) (ht : T ≤ t)
    (hm : 87 ≤ m) (hn : 0 ≤ n) (hl : 134 ≤ m+2*n) :
    D T m n ≤ D t m n := by
  rw [expansion _ _ _ hT, expansion _ _ _ (hT.trans_le ht)]
  have a : 0 ≤ m+2*n-134 := by linarith
  have b : 0 ≤ 6*m-517 := by linarith
  have c : 0 ≤ 15*m-583 := by linarith
  have d : 0 ≤ 20*m-398 := by linarith
  have e : 0 ≤ 15*m-150 := by linarith
  have f : 0 ≤ 6*m-24 := by linarith
  have p : 0 < T := by linarith
  have q : 0 < t := by linarith
  have r : 0 < T-1 := by linarith
  have s : 0 < t-1 := by linarith
  unfold loss H J
  gcongr
def S (x : ℝ) := x * P (1/log x) / log x
def Y (f : ℝ → ℝ) (x : ℝ) :=
  (log x)^6/x^2 * (exp 1*x/log x*f (x/exp 1) - f x ^ 2)

theorem comparison (x m n : ℝ) (f : ℝ → ℝ) (hx : 0 < x) (ht : 1 < log x)
    (hf : 0 ≤ f x)
    (lo : S (x/exp 1) - m*((x/exp 1)/log (x/exp 1)^6) < f (x/exp 1))
    (hi : f x < S x + n*(x/log x^6)) :
    D (log x) m n < Y f x := by
  have p : 0 < log x := by linarith
  have q : 0 < log x-1 := by linarith
  unfold Y
  apply lt_of_eq_of_lt (b := (log x)^6/x^2 *
    (exp 1*x/log x*(S (x/exp 1)-m*((x/exp 1)/log (x/exp 1)^6))
       - (S x + n*(x/log x^6))^2))
  · unfold S D
    rw [log_div hx.ne' (exp_pos _).ne', log_exp]
    field_simp
    ring
  · gcongr

theorem endpoint : (26618:ℝ)/100000 < D 3401 716 956 ∧
    (1:ℝ)/5 < D 3401 790 1030 := by
  norm_num [D, P]

def bracket (g : ℝ → ℝ) (A a b : ℝ) : Prop :=
  ∀ x ≥ exp A, S x - a*(x/log x^6) < g x ∧ g x < S x + b*(x/log x^6)
def perturb (f g : ℝ → ℝ) (A r s : ℝ) : Prop :=
  ∀ x ≥ exp A, -(r*(x/log x^6)) ≤ f x - g x ∧ f x - g x ≤ s*(x/log x^6)

theorem robust {f g : ℝ → ℝ} {A a b r s T : ℝ}
    (hg : bracket g A a b) (hf : ∀ x > 0, 0 ≤ f x) (he : perturb f g A r s)
    (hA : 0 < A) (ht : A+1 ≤ T)
    (hm : 87 ≤ a+r) (hn : 0 ≤ b+s) (hl : 134 ≤ a+r+2*(b+s)) :
    ∀ x ≥ exp T, D T (a+r) (b+s) < Y f x := by
  intro x hx
  have hp := (exp_pos T).trans_le hx
  have ht' : T ≤ log x := by simpa using log_le_log (exp_pos T) hx
  have hx' : exp A ≤ x :=
    le_trans (exp_le_exp.mpr (by linarith : A ≤ T)) hx
  have hy : exp A ≤ x/exp 1 := by
    rw [le_div_iff₀ (exp_pos _), ← exp_add]
    exact (exp_le_exp.mpr ht).trans hx
  refine (transfer _ _ _ _ (by linarith) ht' hm hn hl).trans_lt ?_
  apply comparison _ _ _ _ hp (by linarith) (hf x hp)
  · linarith only [(hg _ hy).1, (he _ hy).1]
  · linarith only [(hg _ hx').2, (he _ hx').2]

def piCount (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊

theorem symmetric {B : ℝ} (hB : 0 ≤ B)
    (input : bracket piCount 3400 166 406)
    (f : ℝ → ℝ) (hf : ∀ x > 0, 0 ≤ f x)
    (err : ∀ x ≥ exp 3400, |f x - piCount x| ≤ B*x/log x^6) :
    ∀ x ≥ exp 3401, D 3401 (166+B) (406+B) < Y f x := by
  apply robust input hf _ (by norm_num) (by norm_num) (by linarith)
    (by linarith) (by linarith)
  intro x hx
  rw [← mul_div_assoc]
  exact abs_le.mp (err x hx)

theorem benchmark (input : bracket piCount 3400 166 406)
    (f : ℝ → ℝ) (hf : ∀ x > 0, 0 ≤ f x)
    (err : ∀ x ≥ exp 3400, |f x - piCount x| ≤ 550*x/log x^6) :
    ∀ x ≥ exp 3401, 26618/100000 < Y f x := by
  intro x hx
  have h := symmetric (by norm_num : (0:ℝ) ≤ 550) input f hf err x hx
  rw [show (166:ℝ)+550=716 by norm_num, show (406:ℝ)+550=956 by norm_num] at h
  exact endpoint.1.trans h

theorem increased (input : bracket piCount 3400 166 406)
    (f : ℝ → ℝ) (hf : ∀ x > 0, 0 ≤ f x)
    (err : ∀ x ≥ exp 3400, |f x - piCount x| ≤ 624*x/log x^6) :
    ∀ x ≥ exp 3401, 1/5 < Y f x := by
  intro x hx
  have h := symmetric (by norm_num : (0:ℝ) ≤ 624) input f hf err x hx
  rw [show (166:ℝ)+624=790 by norm_num, show (406:ℝ)+624=1030 by norm_num] at h
  exact endpoint.2.trans h
#print axioms robust
#print axioms benchmark
#print axioms increased
end
end Stability
