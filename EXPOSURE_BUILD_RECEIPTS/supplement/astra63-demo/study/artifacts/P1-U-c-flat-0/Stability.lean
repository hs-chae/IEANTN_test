import Mathlib

namespace Stability
noncomputable section
def P (z : ℝ) := 1 + z + 2*z^2 + 6*z^3 + 24*z^4
def H (u : ℝ) := 838*u + 5628*u^2 + 18410*u^3 + 42520*u^4 + 84920*u^5 +
  256828*u^6 + 67660*u^7 + 50467*u^8 + 26002*u^9 + 8860*u^10 + 1802*u^11 + 166*u^12
def B (a b u z : ℝ) := (1-H u)/(1+u)^6 - a*u*(1+u)^5 -
  b*z*(2*P z + (812+b)*z^5)

set_option maxHeartbeats 2000000
theorem identity {u z : ℝ} (hu : 0 < u) (hz : z = u/(1+u)) (a b : ℝ) :
    ((1+u)*(P u - (166+a)*u^5) - (P z + (406+b)*z^5)^2)/z^4 = B a b u z := by
  subst z
  unfold B H P
  field_simp
  ring

theorem compare {a b u z U Z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 < u) (hz : 0 < z) (hU : u ≤ U) (hZ : z ≤ Z)
    (hc : 0 ≤ B a b U Z) : B a b U Z ≤ B a b u z := by
  have hp : 0 < U := hu.trans_le hU
  have hq : 0 < Z := hz.trans_le hZ
  unfold B P at *
  have hn : 0 ≤ 1-H U := by
    have hh : 0 ≤ (1-H U)/(1+U)^6 := by
      have h₁ : 0 ≤ a*U*(1+U)^5 := by positivity
      have h₂ : 0 ≤ b*Z*(2*(1 + Z + 2*Z^2 + 6*Z^3 + 24*Z^4) + (812+b)*Z^5) := by positivity
      linarith only [hc, h₁, h₂]
    simpa using (le_div_iff₀ (show 0 < (1+U)^6 by positivity)).mp hh
  apply sub_le_sub
  · apply sub_le_sub
    · have hm : H u ≤ H U := by unfold H; gcongr
      have hn2 : 0 ≤ 1-H u := by linarith
      gcongr
    · gcongr
  · gcongr

theorem transfer {a b u z U Z F G : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 < u) (hz : 0 < z) (hU : u ≤ U) (hZ : z ≤ Z)
    (hr : z = u/(1+u)) (hc : 0 ≤ B a b U Z)
    (hF : 0 ≤ F) (hf : F < P z + (406+b)*z^5) (hg : P u - (166+a)*u^5 < G) :
    B a b U Z < ((1+u)*G - F^2)/z^4 := by
  apply lt_of_le_of_lt (compare ha hb hu hz hU hZ hc)
  rw [← identity hu hr]
  gcongr

theorem budget550 : 266182/1000000 < B 550 550 (1/3400) (1/3401) := by
  norm_num [B, H, P]
theorem budget624 : 1/5 < B 624 624 (1/3400) (1/3401) := by
  norm_num [B, H, P]
theorem budget625 : B 625 625 (1/3400) (1/3401) < 1/5 := by
  norm_num [B, H, P]
#print axioms transfer
#print axioms budget550
#print axioms budget624
#print axioms budget625

open Real
def S (x : ℝ) := x * (1/log x) * P (1/log x)
def band (p : ℝ → ℝ) : Prop := ∀ y ≥ exp 3400,
  S y - 166*y/(log y)^6 < p y ∧ p y < S y + 406*y/(log y)^6

def F (f : ℝ → ℝ) (x : ℝ) := log x * f x / x

lemma scaled {p f : ℝ → ℝ} (hp : band p)
    (he : ∀ y ≥ exp 3400, |f y - p y| ≤ 550*y/(log y)^6)
    {y : ℝ} (hy : exp 3400 ≤ y) :
    P (1/log y) - (166+550)*(1/log y)^5 < F f y ∧
    F f y < P (1/log y) + (406+550)*(1/log y)^5 := by
  have yp := (exp_pos _).trans_le hy
  have ht : 0 < log y := by
    have h := log_le_log (exp_pos _) hy
    rw [log_exp] at h
    linarith
  obtain ⟨h₁,h₂⟩ := hp y hy
  obtain ⟨h₃,h₄⟩ := abs_le.mp (he y hy)
  unfold F
  unfold S at *
  constructor <;> field_simp at * <;> linarith

theorem benchmark {p f : ℝ → ℝ} (hp : band p)
    (hn : ∀ y, 0 ≤ f y)
    (he : ∀ y ≥ exp 3400, |f y - p y| ≤ 550*y/(log y)^6)
    {x : ℝ} (hx : exp 3401 ≤ x) :
    266182/1000000 < (log x)^6/x^2 * (exp 1*x/log x*f (x/exp 1) - f x^2) := by
  have xp := (exp_pos _).trans_le hx
  have ep := exp_pos 1
  have ht := log_le_log (exp_pos _) hx
  rw [log_exp] at ht
  have tp : 0 < log x := by linarith
  have wp : 0 < log x - 1 := by linarith
  have hx' : exp 3400 ≤ x := (exp_le_exp.mpr (by norm_num : (3400:ℝ) ≤ 3401)).trans hx
  have hy : exp 3400 ≤ x/exp 1 := by
    rw [le_div_iff₀ ep, ← exp_add]
    norm_num
    exact hx
  have hl : log (x/exp 1) = log x - 1 := by rw [log_div xp.ne' ep.ne', log_exp]
  have hg := (scaled hp he hy).1
  rw [hl] at hg
  have hc := le_trans (by norm_num : (0:ℝ) ≤ 266182/1000000) budget550.le
  have hf : 0 ≤ F f x := by unfold F; exact div_nonneg (mul_nonneg tp.le (hn x)) xp.le
  have r := transfer (by norm_num) (by norm_num)
    (by positivity : 0 < 1/(log x - 1)) (by positivity : 0 < 1/log x)
    (one_div_le_one_div_of_le (by norm_num) (by linarith : 3400 ≤ log x - 1))
    (one_div_le_one_div_of_le (by norm_num) ht)
    (by field_simp; ring) hc hf (scaled hp he hx').2 hg
  apply lt_of_lt_of_eq (budget550.trans r)
  unfold F
  rw [hl]
  field_simp
  ring

#print axioms benchmark
end
end Stability
