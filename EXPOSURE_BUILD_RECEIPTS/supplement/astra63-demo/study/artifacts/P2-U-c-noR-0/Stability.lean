import Mathlib

noncomputable section
namespace Stability
def p (z : ℝ) := 1+z+2*z^2+6*z^3+24*z^4
def C (z : ℝ) := 72+132*z+288*z^2+576*z^3
def D (z : ℝ) := 206+311*z+272*z^2+126*z^3+24*z^4

set_option maxHeartbeats 2000000

theorem transfer {v r a b L U : ℝ}
    (hv : 0 < v) (hr : 0 < r) (he : r = v/(1+v))
    (ha : 0 ≤ a) (hau : a ≤ p r + U*r^5)
    (hb : p v - L*v^5 ≤ b) :
    1+v*D v-L*v*(1+v)^5-r*(C r+U*(2*p r+U*r^5)) ≤
      ((1+v)*b-a^2)/r^4 := by
  have id : (1+v)*p v = 1+2*r+5*r^2+16*r^3+65*r^4+r^4*v*D v := by
    rw [he]
    unfold p D
    field_simp
    ring
  have sq : p r ^ 2 = 1+2*r+5*r^2+16*r^3+64*r^4+r^5*C r := by
    unfold p C
    ring
  apply (le_div_iff₀ (by positivity : 0 < r^4)).mpr
  calc
    _ = (1+v)*(p v - L*v^5) - (p r + U*r^5)^2 := by
      rw [mul_sub, id, add_sq, sq]
      have h : r^4*(1+v)^4 = v^4 := by
        rw [← mul_pow, he, div_mul_cancel₀ _ (by positivity)]
      linear_combination -L*v*(1+v)*h
    _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_left hb (by positivity))
      (pow_le_pow_left₀ ha hau 2)

theorem simple {v r a b L U : ℝ}
    (hv : 0 < v) (hv' : v ≤ 1/4096) (hr : 0 < r) (he : r = v/(1+v))
    (ha : 0 ≤ a) (hau : a ≤ p r + U*r^5)
    (hb : p v - L*v^5 ≤ b) (hl : 0 ≤ L) (hu : 0 ≤ U) (hu' : U ≤ 2000) :
    1+(133-1.002*L-2.001*U)*v ≤ ((1+v)*b-a^2)/r^4 := by
  have rv : r ≤ v := by rw [he]; exact div_le_self hv.le (by linarith)
  have rr := rv.trans hv'
  have d : 206 ≤ D v := by unfold D; simp only [add_assoc]; exact le_add_of_nonneg_right (by positivity)
  have c : C r ≤ 73 := by
    calc
      _ ≤ C (1/4096) := by unfold C; gcongr
      _ ≤ _ := by norm_num [C]
  have pc : 2*p r+U*r^5 ≤ 2.001 := by
    calc
      _ ≤ 2*p (1/4096)+2000*(1/4096)^5 := by unfold p; gcongr
      _ ≤ _ := by norm_num [p]
  have m : (1+v)^5 ≤ 1.002 := by
    calc
      _ ≤ (1+(1:ℝ)/4096)^5 := by gcongr
      _ ≤ _ := by norm_num
  apply le_trans _ (transfer hv hr he ha hau hb)
  calc
    _ = 1+v*206-L*v*1.002-v*(73+U*2.001) := by ring
    _ ≤ _ := by
      have cp : 0 ≤ C r := by unfold C; positivity
      have pp : 0 ≤ p r := by unfold p; positivity
      gcongr

open Real

def S (x : ℝ) := x*p (1/log x)/log x
def F (f : ℝ → ℝ) (x : ℝ) := log x * f x / x
def Y (f : ℝ → ℝ) (x : ℝ) :=
  (log x)^6/x^2 * ((exp 1*x/log x)*f (x/exp 1)-(f x)^2)

theorem normalize {f g : ℝ → ℝ} {x : ℝ} (hx : exp 4096 ≤ x)
    (br : S x + 112*x/(log x)^6 < g x ∧ g x < S x + 129*x/(log x)^6)
    (err : |f x - g x| ≤ 950*x/(log x)^6) :
    p (1/log x) - 838*(1/log x)^5 ≤ F f x ∧
    F f x ≤ p (1/log x) + 1079*(1/log x)^5 := by
  have xp := lt_of_lt_of_le (exp_pos _) hx
  have ht : 4096 ≤ log x := by rwa [le_log_iff_exp_le xp]
  have tp : 0 < log x := by linarith
  obtain ⟨a,b⟩ := abs_le.mp err
  obtain ⟨l,u⟩ := br
  have eq (k : ℝ) : p (1/log x) + k*(1/log x)^5 =
      log x * (S x + k*x/(log x)^6) / x := by
    unfold S
    field_simp
  unfold F
  rw [sub_eq_add_neg, ← neg_mul, eq, eq]
  constructor <;> gcongr <;> simp only [div_eq_mul_inv] at a b l u ⊢ <;> linarith

theorem benchmark (f g : ℝ → ℝ)
    (nn : ∀ x, 0 < x → 0 ≤ f x)
    (br : ∀ x, exp 4096 ≤ x →
      S x + 112*x/(log x)^6 < g x ∧ g x < S x + 129*x/(log x)^6)
    (err : ∀ x, exp 4096 ≤ x → |f x - g x| ≤ 950*x/(log x)^6)
    {x : ℝ} (hx : exp 4097 ≤ x) : 3/10 < Y f x := by
  have xp := lt_of_lt_of_le (exp_pos _) hx
  have ht : 4097 ≤ log x := by rwa [le_log_iff_exp_le xp]
  have tp : 0 < log x := by linarith
  have tm : 4096 ≤ log x - 1 := by linarith
  have mp : 0 < log x - 1 := by linarith
  have x1 : exp 4096 ≤ x := (le_log_iff_exp_le xp).mp (by linarith)
  have x2 : exp 4096 ≤ x/exp 1 := by
    rw [le_div_iff₀ (exp_pos _), ← exp_add]
    norm_num
    exact hx
  have lq : log (x/exp 1) = log x - 1 := by
    rw [log_div xp.ne' (exp_pos _).ne', log_exp]
  have A := (normalize x1 (br _ x1) (err _ x1)).2
  have B := (normalize x2 (br _ x2) (err _ x2)).1
  rw [lq] at B
  have fa : 0 ≤ F f x := by
    have := nn _ xp
    unfold F
    positivity
  have vv : 1/(log x-1) ≤ 1/4096 := by gcongr
  have re : 1/log x = 1/(log x-1)/(1+1/(log x-1)) := by
    field_simp
    ring
  have bound := simple (by positivity) vv (by positivity) re fa A B
    (by norm_num) (by norm_num) (by norm_num)
  apply lt_of_lt_of_le _ (bound.trans (le_of_eq _))
  · linarith only [vv]
  · unfold F Y
    rw [lq]
    field_simp
    ring

#print axioms transfer
#print axioms simple
#print axioms benchmark
end Stability
