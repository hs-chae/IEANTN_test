import Mathlib

noncomputable section
open Real
namespace Stability
set_option maxHeartbeats 4000000

def P (z : ℝ) := 1 + z + 2*z^2 + 6*z^3 + 24*z^4
def loss (w : ℝ) :=
  13556*w + 99915*w^2 + 363510*w^3 + 902135*w^4 +
  1772446*w^5 + 7418061*w^6 + 1779740*w^7 + 1281935*w^8 +
  644810*w^9 + 215900*w^10 + 43330*w^11 + 3950*w^12

lemma endpoint {w : ℝ} (hw : 0 < w) (h : w ≤ 1/3400) :
    loss w < 4 := by
  calc
    _ ≤ loss (1/3400) := by unfold loss; gcongr
    _ < _ := by norm_num [loss]

lemma core {w z : ℝ} (hw : 0 < w) (h : w ≤ 1/3400)
    (hz : z = w/(1+w)) :
    z^4 / 5 < (1+w)*(P w - 790*w^5) - (P z + 1030*z^5)^2 := by
  have he :
      5*(1+w)^10*((1+w)*(P w - 790*w^5) - (P z + 1030*z^5)^2 - z^4/5)
        = w^4*(4-loss w) := by
    rw [hz]
    unfold P loss
    field_simp
    ring
  have hp := sub_pos.mpr (endpoint hw h)
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (show 0 ≤ 5*(1+w)^10 by positivity)
  rw [he]
  positivity


def S (x : ℝ) := x*(1/log x)*P (1/log x)

def Bracket (g : ℝ → ℝ) : Prop :=
  ∀ x, exp 3400 ≤ x →
    S x - 166*x/(log x)^6 < g x ∧ g x < S x + 406*x/(log x)^6

def Budget (f g : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ x, exp 3400 ≤ x → |f x - g x| ≤ B*x/(log x)^6

variable {f g : ℝ → ℝ} {B x : ℝ}

lemma envelope (hg : Bracket g) (hf : Budget f g B) (hb : B ≤ 624)
    (hx : exp 3400 ≤ x) :
    x*(1/log x)*(P (1/log x)-790*(1/log x)^5) < f x ∧
    f x < x*(1/log x)*(P (1/log x)+1030*(1/log x)^5) := by
  have xp := (exp_pos _).trans_le hx
  have e := (hf x hx).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb xp.le)
      (by positivity))
  obtain ⟨a,b⟩ := abs_le.mp e
  obtain ⟨c,d⟩ := hg x hx
  unfold S at c d
  simp only [div_eq_mul_inv, ← inv_pow, one_mul] at *
  constructor <;> linarith only [a,b,c,d]

theorem robust (hg : Bracket g) (hf : Budget f g B) (hb : B ≤ 624)
    (hn : ∀ y, 0 < y → 0 ≤ f y) (hx : exp 3401 ≤ x) :
    1/5 < (log x)^6/x^2 *
      (exp 1*x/log x*f (x/exp 1) - (f x)^2) := by
  have xp := (exp_pos _).trans_le hx
  have ht : 3401 ≤ log x := by rwa [le_log_iff_exp_le xp]
  have tp : 0 < log x := by linarith
  have hp : 0 < log x - 1 := by linarith
  have ep := exp_pos 1
  have hy : exp 3400 ≤ x/exp 1 := by
    rw [le_div_iff₀ ep, ← exp_add]
    norm_num
    exact hx
  have hx' : exp 3400 ≤ x := le_trans (exp_le_exp.mpr (by norm_num)) hx
  have lower := (envelope hg hf hb hy).1
  rw [log_div xp.ne' ep.ne', log_exp] at lower
  have upper := (envelope hg hf hb hx').2
  have hw : 0 < 1/(log x - 1) := by positivity
  have hc := core hw (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3400)
      (by linarith)) (z := 1/log x) (by field_simp; ring)
  let z := 1/log x
  let w := 1/(log x-1)
  let L := P w - 790*w^5
  let U := P z + 1030*z^5
  have h1 : x^2*z^2*((1+w)*L) < exp 1*x/log x*f (x/exp 1) := by
    refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left lower
      (by positivity : 0 < exp 1*x/log x))
    change x^2*z^2*((1+w)*L) = exp 1*x/log x*(x/exp 1*w*L)
    unfold z w
    field_simp
    ring
  have h2 : f x ^ 2 ≤ x^2*z^2*U^2 := by
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (hn _ xp) upper.le _
  have hz : 0 < z := by unfold z; positivity
  calc
    (1:ℝ)/5 = (log x)^6/x^2 * (x^2*z^2*(z^4/5)) := by
      unfold z
      field_simp
    _ < _ := by
      apply mul_lt_mul_of_pos_left _ (by positivity)
      apply lt_trans (mul_lt_mul_of_pos_left hc (by positivity : 0 < x^2*z^2))
      change x^2*z^2*((1+w)*L-U^2) < _
      rw [mul_sub]
      exact (sub_lt_sub_right h1 _).trans_le (sub_le_sub_left h2 _)

#print axioms robust
end Stability

namespace Stability
def piR (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊

theorem benchmark (input : Bracket piR) (f : ℝ → ℝ)
    (err : Budget f piR 550) (nonneg : ∀ y, 0 < y → 0 ≤ f y)
    (x : ℝ) (hx : Real.exp 3401 ≤ x) :
    1/5 < (Real.log x)^6/x^2 *
      (Real.exp 1*x/Real.log x*f (x/Real.exp 1) - (f x)^2) :=
  robust input err (by norm_num) nonneg hx

#print axioms benchmark
end Stability
