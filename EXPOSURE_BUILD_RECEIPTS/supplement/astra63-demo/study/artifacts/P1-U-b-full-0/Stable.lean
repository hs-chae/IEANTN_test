import Mathlib

noncomputable section
open Real
namespace Stable

def P (t c : ℝ) := 1 + 1/t + 2/t^2 + 6/t^3 + 24/t^4 + c/t^5
def F (r s t : ℝ) :=
  t^4 * (t/(t-1)*P (t-1) (-166-r) - P t (406+s)^2)

def loss (r s q w : ℝ) :=
  (838+r+2*s+6*q)*w + (5628+11*r+12*s+15*q)*w^2 +
  (18410+55*r+32*s+20*q)*w^3 + (42520+165*r+56*s+15*q)*w^4 +
  (84920+330*r+102*s+6*q)*w^5 + (256828+462*r+880*s+s^2+q)*w^6 +
  (67660+462*r)*w^7 + (50467+330*r)*w^8 + (26002+165*r)*w^9 +
  (8860+55*r)*w^10 + (1802+11*r)*w^11 + (166+r)*w^12

set_option maxHeartbeats 3000000 in
lemma ident (r s q w : ℝ) (hw : 0 < w) :
    (1+w)^6 * (q - F r s ((1+w)/w)) = q-1+loss r s q w := by
  unfold F
  have h : (1+w)/w - 1 = 1/w := by field_simp; ring
  rw [h]
  unfold P loss
  field_simp
  ring

lemma test (r s q t : ℝ) (ht : 1 < t) :
    q ≤ F r s t ↔ q - 1 + loss r s q (1/(t-1)) ≤ 0 := by
  have hw : 0 < 1/(t-1) := by exact one_div_pos.mpr (by linarith)
  have eq := ident r s q _ hw
  have e : (1+1/(t-1))/(1/(t-1)) = t := by
    have : 0 < t-1 := by linarith
    field_simp
    ring
  rw [e] at eq
  rw [← eq, ← mul_zero ((1+1/(t-1))^6), mul_le_mul_iff_right₀ (by positivity), sub_nonpos]

set_option maxHeartbeats 1200000 in
theorem persist {r s q T t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hq : 0 ≤ q) (hT : 1 < T) (ht : T ≤ t) (he : q ≤ F r s T) :
    q ≤ F r s t := by
  rw [test _ _ _ _ (hT.trans_le ht)]
  rw [test _ _ _ _ hT] at he
  have hp : 0 < T-1 := by linarith
  have hp' : 0 < t-1 := by linarith
  have hm := one_div_le_one_div_of_le hp (sub_le_sub_right ht 1)
  apply le_trans _ he
  unfold loss
  gcongr

#print axioms persist

def Y (f : ℝ → ℝ) (x : ℝ) :=
  log x ^ 6 / x^2 * (exp 1 * x / log x * f (x / exp 1) - f x ^ 2)

def S (x : ℝ) := x/log x + x/log x^2 + 2*x/log x^3 + 6*x/log x^4 + 24*x/log x^5

def Bracket (p : ℝ → ℝ) :=
  ∀ y : ℝ, exp 3400 ≤ y →
  S y - 166*y/log y^6 < p y ∧ p y < S y + 406*y/log y^6

def Budget (p f : ℝ → ℝ) (T r s : ℝ) :=
  ∀ y : ℝ, exp (T-1) ≤ y →
  -r*y/log y^6 ≤ f y - p y ∧ f y - p y ≤ s*y/log y^6

lemma transfer {p f : ℝ → ℝ} {T r s y : ℝ}
    (hb : Bracket p) (hf : Budget p f T r s)
    (hT : 3401 ≤ T) (hy : exp (T-1) ≤ y) :
    P (log y) (-166-r) < log y * f y / y ∧
    log y * f y / y < P (log y) (406+s) := by
  have yp := (exp_pos _).trans_le hy
  have yl := exp_le_exp.mp (hy.trans_eq (exp_log yp).symm)
  have lp : 0 < log y := by linarith
  obtain ⟨l,u⟩ := hb y ((exp_le_exp.mpr (by linarith : (3400 : ℝ) ≤ T-1)).trans hy)
  obtain ⟨a,b⟩ := hf y hy
  have eq (c : ℝ) : P (log y) c =
      (log y / y) * (S y + c*y/log y^6) := by
    unfold P S
    field_simp
  rw [eq, eq, show log y * f y / y = log y / y * f y by ring]
  constructor
  · apply mul_lt_mul_of_pos_left _ (by positivity)
    simp only [div_eq_mul_inv] at l a ⊢
    linarith
  · apply mul_lt_mul_of_pos_left _ (by positivity)
    simp only [div_eq_mul_inv] at u b ⊢
    linarith

set_option maxHeartbeats 900000 in
theorem robust {p f : ℝ → ℝ} {T r s q x : ℝ}
    (hb : Bracket p) (hf : Budget p f T r s) (hn : ∀ y, 0 ≤ f y)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hT : 3401 ≤ T) (he : q ≤ F r s T) (hx : exp T ≤ x) :
    q < Y f x := by
  have xp := (exp_pos _).trans_le hx
  have xl := exp_le_exp.mp (hx.trans_eq (exp_log xp).symm)
  have lp : 0 < log x := by linarith
  have lm : 0 < log x - 1 := by linarith
  have a := (transfer hb hf hT (y := x / exp 1)
    (by rw [exp_sub]; gcongr)).1
  rw [log_div xp.ne' (exp_pos _).ne', log_exp] at a
  have b := (transfer hb hf hT
    ((exp_le_exp.mpr (by linarith : T-1 ≤ T)).trans hx)).2
  have fn := hn x
  have bs : (log x * f x / x)^2 < P (log x) (406+s)^2 :=
    pow_lt_pow_left₀ b (by positivity) (by decide)
  apply lt_of_le_of_lt (persist hr hs hq (by linarith : 1 < T) xl he)
  unfold F
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left
    (sub_lt_sub (mul_lt_mul_of_pos_left a
      (show 0 < log x / (log x - 1) by positivity)) bs)
    (show 0 < log x ^ 4 by positivity))
  unfold Y
  field_simp

theorem benchmark {p f : ℝ → ℝ} (hb : Bracket p)
    (hn : ∀ y, 0 ≤ f y)
    (hf : ∀ y : ℝ, exp 3400 ≤ y → |f y - p y| ≤ 550*y/log y^6)
    {x : ℝ} (hx : exp 3401 ≤ x) :
    26618238/100000000 < Y f x := by
  have h : Budget p f 3401 550 550 := by
    intro y hy
    norm_num at hy
    simpa only [neg_mul, neg_div] using abs_le.mp (hf y hy)
  apply robust hb h hn (by norm_num) (by norm_num) (by norm_num) le_rfl _ hx
  norm_num [F, P]

#print axioms robust
#print axioms benchmark

set_option maxHeartbeats 1000000 in
theorem tests :
    F 550 550 3401 < 26618239/100000000 ∧
    1/5 < F 624.96992 624.96992 3401 ∧
    F 624.96993 624.96993 3401 < 1/5 ∧
    0 < F 851.52545 851.52545 3401 ∧
    F 851.52546 851.52546 3401 < 0 := by
  norm_num [F, P]
#print axioms tests
end Stable
