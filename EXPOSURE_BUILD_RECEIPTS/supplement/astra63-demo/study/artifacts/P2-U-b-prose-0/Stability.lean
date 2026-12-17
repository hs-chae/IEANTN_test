import Mathlib

open Real
namespace Stability
set_option maxHeartbeats 1200000

def P (u : ℝ) := 1+u+2*u^2+6*u^3+24*u^4
def Q (u : ℝ) := 1+2*u+5*u^2+16*u^3+65*u^4+206*u^5

lemma shift {u y : ℝ} (hy : 0 ≤ y) (h : y = u*(1+y)) :
    Q u ≤ (1+y)*P y := by
  have e : u = y/(1+y) := (eq_div_iff (by positivity)).mpr h.symm
  rw [e]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (1+y)^5 by positivity)
  apply sub_nonneg.mp
  have id : (1+y)*P y*(1+y)^5 - Q (y/(1+y))*(1+y)^5 =
      517*y^6+583*y^7+398*y^8+150*y^9+24*y^10 := by
    unfold P Q
    field_simp
    ring
  rw [id]
  positivity

def tailCost (u H : ℝ) :=
  132*u+288*u^2+576*u^3+H*(2*(u+2*u^2+6*u^3+24*u^4)+H*u^5)

lemma square {u H R : ℝ} (hu : 0 < u) (ub : u ≤ 1/4096)
    (ha : 0 ≤ H) (hb : H ≤ 2000)
    (hr : 0 ≤ R) (hR : R ≤ P u+H*u^5) :
    R^2 ≤ Q u-u^4-134*u^5+u^5*(2*H+3) := by
  have cost : tailCost u H ≤ 3 := by
    calc
      _ ≤ tailCost (1/4096) 2000 := by unfold tailCost; gcongr
      _ ≤ 3 := by norm_num [tailCost]
  calc
    _ ≤ (P u+H*u^5)^2 := pow_le_pow_left₀ hr hR _
    _ = Q u-u^4-134*u^5+u^5*(2*H+tailCost u H) := by
      unfold P Q tailCost
      ring
    _ ≤ _ := by gcongr

theorem transfer {u y H m L R : ℝ}
    (hu : 0 < u) (uy : u ≤ y) (yb : y ≤ 1/4096)
    (h : y = u*(1+y)) (hm : m ≤ 0) (ha : 0 ≤ H) (hb : H ≤ 2000)
    (hl : (1+y)*P y + m*u^5*(1+y)^6 ≤ L)
    (hr : 0 ≤ R) (hR : R ≤ P u+H*u^5) :
    (1+(131+501*m/500-2*H)*u)*u^4 ≤ L-R^2 := by
  have hy := hu.le.trans uy
  have pw : (1+y)^6 ≤ 501/500 := by
    calc
      _ ≤ (1+(1:ℝ)/4096)^6 := by gcongr
      _ ≤ _ := by norm_num
  have neg := mul_le_mul_of_nonpos_left pw
    (mul_nonpos_of_nonpos_of_nonneg hm (pow_nonneg hu.le 5))
  linarith only [hl, shift hy h, neg, square hu (uy.trans yb) ha hb hr hR]

#print axioms transfer

noncomputable def S (x : ℝ) := x * P (1/log x) / log x
noncomputable def Y (f : ℝ → ℝ) (x : ℝ) :=
  (log x)^6 / x^2 * (exp 1 * x / log x * f (x/exp 1) - f x ^ 2)

def Bracket (p : ℝ → ℝ) := ∀ w : ℝ, exp 4096 ≤ w →
  S w + 112*w/(log w)^6 < p w ∧ p w < S w + 129*w/(log w)^6

def Budget (p f : ℝ → ℝ) (B : ℝ) := ∀ w : ℝ, exp 4096 ≤ w →
  |f w - p w| ≤ B*w/(log w)^6

theorem robust {p f : ℝ → ℝ} (bp : Bracket p) (hf : ∀ w, 0 ≤ f w)
    {B : ℝ} (b₁ : 112 ≤ B) (b₂ : B ≤ 1871) (err : Budget p f B)
    {x : ℝ} (hx : exp 4097 ≤ x) :
    1 - (7388+1501*B)/(500*4097) ≤ Y f x := by
  let z := x / exp 1
  let t := log x
  have xp : 0 < x := lt_of_lt_of_le (exp_pos _) hx
  have zp : 0 < z := by unfold z; positivity
  have xt : 4097 ≤ t := by
    simpa only [Real.log_exp] using Real.log_le_log (exp_pos _) hx
  have x0 : exp 4096 ≤ x := (Real.exp_le_exp.mpr (by norm_num : (4096:ℝ) ≤ 4097)).trans hx
  have z0 : exp 4096 ≤ z := by
    apply (le_div_iff₀ (exp_pos _)).mpr
    rw [← Real.exp_add]
    norm_num
    exact hx
  have lz : log z = t-1 := by
    unfold z
    rw [Real.log_div xp.ne' (exp_pos _).ne', Real.log_exp]
  have tp : 0 < t := by linarith
  have sp : 0 < t-1 := by linarith
  have upper : f x ≤ x*P (1/t)/t + (129+B)*x/t^6 := by
    have up := (bp x x0).2
    unfold S at up
    unfold t
    rw [add_mul, add_div]
    linarith only [up, (abs_le.mp (err x x0)).2]
  have lower : z*P (1/(t-1))/(t-1) + (112-B)*z/(t-1)^6 ≤ f z := by
    have lo := (bp z z0).1
    have er := (abs_le.mp (err z z0)).1
    unfold S at lo
    rw [lz] at lo er
    rw [sub_mul, sub_div]
    linarith only [lo, er]
  have hR : t*f x/x ≤ P (1/t)+(129+B)*(1/t)^5 := by
    calc
      _ ≤ t*(x*P (1/t)/t + (129+B)*x/t^6)/x := by gcongr
      _ = _ := by field_simp
  have hL : (1+1/(t-1))*P (1/(t-1)) + (112-B)*(1/t)^5*(1+1/(t-1))^6 ≤
      t*f z/z := by
    calc
      _ = t*(z*P (1/(t-1))/(t-1)+(112-B)*z/(t-1)^6)/z := by
        field_simp
        ring
      _ ≤ _ := by gcongr
  have hu : 0 < 1/t := by positivity
  have uy : 1/t ≤ 1/(t-1) := by gcongr; linarith
  have yb : 1/(t-1) ≤ 1/4096 := by gcongr; linarith
  have eq : 1/(t-1) = 1/t*(1+1/(t-1)) := by field_simp; ring
  have r := transfer hu uy yb eq (by linarith : 112-B ≤ 0)
    (by linarith : 0 ≤ 129+B) (by linarith) hL
    (div_nonneg (mul_nonneg tp.le (hf x)) xp.le) hR
  have ident : t*f z/z - (t*f x/x)^2 = Y f x * (1/t)^4 := by
    change t*f z/z - (t*f x/x)^2 =
      t^6/x^2*(exp 1*x/t*f z-f x^2)*(1/t)^4
    unfold z
    field_simp
  rw [ident] at r
  refine le_trans ?_ (le_of_mul_le_mul_right r (by positivity))
  have bound : 1/t ≤ 1/4097 := by gcongr
  linarith only [mul_le_mul_of_nonneg_left bound
    (by linarith : 0 ≤ 7388+1501*B)]

theorem benchmark {p f : ℝ → ℝ} (bp : Bracket p) (hf : ∀ w, 0 ≤ f w)
    (err : Budget p f 950) {x : ℝ} (hx : exp 4097 ≤ x) :
    3/10 ≤ Y f x := by
  exact le_trans (by norm_num) (robust bp hf (by norm_num) (by norm_num) err hx)

#print axioms robust
#print axioms benchmark

theorem test1086 {p f : ℝ → ℝ} (bp : Bracket p) (hf : ∀ w, 0 ≤ f w)
    (err : Budget p f 1086) {x : ℝ} (hx : exp 4097 ≤ x) :
    1/5 ≤ Y f x := by
  exact le_trans (by norm_num) (robust bp hf (by norm_num) (by norm_num) err hx)

#print axioms test1086
theorem test1359 {p f : ℝ → ℝ} (bp : Bracket p) (hf : ∀ w, 0 ≤ f w)
    (err : Budget p f 1359) {x : ℝ} (hx : exp 4097 ≤ x) :
    1/2000 ≤ Y f x := by
  exact le_trans (by norm_num) (robust bp hf (by norm_num) (by norm_num) err hx)

#print axioms test1359
end Stability
