import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
open Real

namespace Stable
noncomputable section

def H (q t : ℝ) := 1/t + 1/t^2 + 2/t^3 + 6/t^4 + 24/t^5 + q/t^6
def D (p z : ℝ) := (p-206)*z + (5*p-311)*z^2 + (10*p-272)*z^3 +
  (10*p-126)*z^4 + (5*p-24)*z^5 + p*z^6
def E (b z : ℝ) := (72+2*b)*z + (132+2*b)*z^2 + (288+4*b)*z^3 +
  (576+12*b)*z^4 + 48*b*z^5 + b^2*z^6
def B (p b t : ℝ) := 1 - D p (1/(t-1)) - E b (1/t)
def Y (f : ℝ → ℝ) (x : ℝ) :=
  (log x)^6/x^2 * (exp 1*x/log x*f (x/exp 1) - f x ^ 2)

set_option maxHeartbeats 2000000

theorem exactB (p b t : ℝ) (ht : 1 < t) :
    B p b t = t^5 * H (-p) (t-1) - t^6 * H b t ^ 2 := by
  have ht' : 0 < t := by linarith
  have hs : 0 < t-1 := by linarith
  let P := t^4+2*t^3+5*t^2+16*t+64
  have h1 : t^5 * H (-p) (t-1) = P + 1 - D p (1/(t-1)) := by
    unfold H P D
    field_simp
    ring
  have h2 : t^6 * H b t ^ 2 = P + E b (1/t) := by
    unfold H P E
    field_simp
    ring
  rw [h1,h2]
  unfold B
  ring

theorem monoB {p b T t : ℝ} (hp : 206 ≤ p) (hb : 0 ≤ b)
    (hT : 1 < T) (ht : T ≤ t) : B p b T ≤ B p b t := by
  have ht' : 0 < t := by linarith
  have hs : 0 < t-1 := by linarith
  have hT' : 0 < T := by linarith
  have hS : 0 < T-1 := by linarith
  have hu := one_div_le_one_div_of_le hT' ht
  have hv := one_div_le_one_div_of_le hS (sub_le_sub_right ht 1)
  unfold B D E
  gcongr <;> linarith

theorem transfer {f : ℝ → ℝ} {x p b T : ℝ} (hp : 206 ≤ p) (hb : 0 ≤ b)
    (hT : 1 < T) (hx : exp T ≤ x) (hf : 0 ≤ f x)
    (lo : x/exp 1 * H (-p) (log (x/exp 1)) < f (x/exp 1))
    (hi : f x ≤ x * H b (log x)) :
    B p b T < Y f x := by
  have hx' := lt_of_lt_of_le (exp_pos _) hx
  have ht := (le_log_iff_exp_le hx').mpr hx
  have ht' := lt_of_lt_of_le hT ht
  have ht0 : 0 < log x := by linarith
  rw [log_div hx'.ne' (exp_pos _).ne', log_exp] at lo
  apply lt_of_le_of_lt (monoB hp hb hT ht)
  rw [exactB _ _ _ ht']
  calc
    _ = (log x)^6/x^2 * (exp 1*x/log x*(x/exp 1 * H (-p) (log x - 1)) -
        (x * H b (log x)) ^ 2) := by
          have he := exp_pos 1
          field_simp
    _ < Y f x := by
      unfold Y
      apply mul_lt_mul_of_pos_left _ (by positivity)
      have hm := mul_lt_mul_of_pos_left lo (by positivity : 0 < exp 1*x/log x)
      have hn := pow_le_pow_left₀ hf hi 2
      linarith only [hm,hn]

#print axioms transfer

def Input (g : ℝ → ℝ) :=
  ∀ y, exp 4096 ≤ y →
    y * H 112 (log y) < g y ∧ g y < y * H 129 (log y)

theorem robust {g f : ℝ → ℝ} (hg : Input g)
    {r : ℝ} (hr : 318 ≤ r)
    (herr : ∀ y, exp 4096 ≤ y → |f y - g y| ≤ r*y/(log y)^6)
    {x : ℝ} (hx : exp 4097 ≤ x) (hf : 0 ≤ f x) :
    B (r-112) (r+129) 4097 < Y f x := by
  have h1 : exp 4096 ≤ x := le_trans (exp_le_exp.mpr (by norm_num : (4096:ℝ) ≤ 4097)) hx
  have h2 : exp 4096 ≤ x / exp 1 := by
    rw [le_div_iff₀ (exp_pos _), ← exp_add]
    norm_num
    exact hx
  apply transfer (by linarith) (by linarith) (by norm_num) hx hf
  · have l := (hg _ h2).1
    have a := (abs_le.mp (herr _ h2)).1
    unfold H at *
    simp only [div_eq_mul_inv] at *
    linarith only [l,a]
  · have u := (hg _ h1).2
    have a := (abs_le.mp (herr _ h1)).2
    unfold H at *
    simp only [div_eq_mul_inv] at *
    linarith only [u,a]

theorem benchmark {g f : ℝ → ℝ} (hg : Input g)
    (herr : ∀ y, exp 4096 ≤ y → |f y - g y| ≤ 950*y/(log y)^6)
    {x : ℝ} (hx : exp 4097 ≤ x) (hf : 0 ≤ f x) :
    3/10 < Y f x := by
  apply lt_trans _ (robust hg (by norm_num : (318:ℝ) ≤ 950) herr hx hf)
  norm_num [B,D,E]

#print axioms robust
#print axioms benchmark
end
end Stable
