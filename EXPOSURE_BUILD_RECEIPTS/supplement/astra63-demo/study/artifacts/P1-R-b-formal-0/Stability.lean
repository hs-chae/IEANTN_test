import Mathlib

namespace Stability
noncomputable section
def P (u : ℝ) := 1 + u + 2*u^2 + 6*u^3 + 24*u^4
def Q (u : ℝ) := 1 + 2*u + 5*u^2 + 16*u^3 + 65*u^4
def D (a v : ℝ) := (6*a-517)*v+(15*a-583)*v^2+(20*a-398)*v^3+
  (15*a-150)*v^4+(6*a-24)*v^5+a*v^6
def E (b u : ℝ) := (132+2*b)*u+(288+4*b)*u^2+(576+12*b)*u^3+
  48*b*u^4+b^2*u^5
def M (a b u v : ℝ) := 1-u*((a+2*b-134)+D a v+E b u)

set_option maxHeartbeats 2000000

theorem endpoint {a b u v U V : ℝ} (ha : 87 ≤ a) (hb : 24 ≤ b)
    (hu : 0 < u) (hv : 0 < v) (hU : u ≤ U) (hV : v ≤ V) :
    M a b U V ≤ M a b u v := by
  have h0 : 0 ≤ a+2*b-134 := by linarith
  have h1 : 0 ≤ 6*a-517 := by linarith
  have h2 : 0 ≤ 15*a-583 := by linarith
  have h3 : 0 ≤ 20*a-398 := by linarith
  have h4 : 0 ≤ 15*a-150 := by linarith
  have h5 : 0 ≤ 6*a-24 := by linarith
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  unfold M D E
  gcongr
  linarith

theorem shifted {u v : ℝ} (a : ℝ) (hv : 0 < v) (h : u = v/(1+v)) :
    (1+v)*(P v - a*v^5) = Q u - u^5*(a-206+D a v) := by
  rw [h]
  unfold P Q D
  field_simp
  ring

theorem normalized {a b u v U V F G : ℝ} (ha : 87 ≤ a) (hb : 24 ≤ b)
    (hu : 0 < u) (hv : 0 < v) (hU : u ≤ U) (hV : v ≤ V)
    (h : u = v/(1+v)) (hf : 0 ≤ F) (hi : F < P u + b*u^5)
    (lo : P v - a*v^5 < G) :
    M a b U V < ((1+v)*G - F^2)/u^4 := by
  apply lt_of_le_of_lt (endpoint ha hb hu hv hU hV)
  apply (lt_div_iff₀ (by positivity : 0 < u^4)).2
  have sq : (P u + b*u^5)^2 = Q u - u^4 + u^5*(72+2*b+E b u) := by
    unfold P Q E
    ring
  calc
    _ = (1+v)*(P v - a*v^5) - (P u + b*u^5)^2 := by
      rw [shifted a hv h, sq]
      unfold M
      ring
    _ < _ := by gcongr

theorem check550 : (266182:ℝ)/1000000 < M 716 956 (1/3401) (1/3400) := by
  norm_num [M, D, E]

#print axioms normalized
#print axioms check550

open Real
def S (x : ℝ) := x / log x * P (1 / log x)

theorem benchmark (p f : ℝ → ℝ)
    (br : ∀ z, exp 3400 ≤ z →
      S z - 166*z/(log z)^6 < p z ∧ p z < S z + 406*z/(log z)^6)
    (err : ∀ z, exp 3400 ≤ z → |f z - p z| ≤ 550*z/(log z)^6)
    (nonneg : ∀ z, 0 ≤ f z) (x : ℝ) (hx : exp 3401 ≤ x) :
    (266182:ℝ)/1000000 <
    (log x)^6/x^2 * ((exp 1*x/log x)*f (x/exp 1) - f x^2) := by
  have xp := (exp_pos _).trans_le hx
  have hxt : 3401 ≤ log x := by rwa [le_log_iff_exp_le xp]
  have ht : 0 < log x := by linarith
  have hs : 0 < log x - 1 := by linarith
  have x0 : exp 3400 ≤ x := (exp_le_exp.mpr (by norm_num : (3400:ℝ) ≤ 3401)).trans hx
  have y0 : exp 3400 ≤ x/exp 1 := by
    rw [le_div_iff₀ (exp_pos _), ← exp_add]
    norm_num
    exact hx
  have normB (z : ℝ) (hz : exp 3400 ≤ z) :
      P (1/log z) - 716*(1/log z)^5 < log z*f z/z ∧
      log z*f z/z < P (1/log z) + 956*(1/log z)^5 := by
    have zp := (exp_pos _).trans_le hz
    have tp : 0 < log z := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3400)
      ((le_log_iff_exp_le zp).2 hz)
    obtain ⟨l,r⟩ := br z hz
    obtain ⟨m,n⟩ := abs_le.mp (err z hz)
    unfold S at l r
    field_simp at l r m n ⊢
    constructor <;> linarith
  have lo := (normB _ y0).1
  rw [Real.log_div xp.ne' (exp_pos _).ne', log_exp] at lo
  have hi := (normB _ x0).2
  have hu : 1/log x ≤ 1/3401 := one_div_le_one_div_of_le (by norm_num) hxt
  have hv : 1/(log x-1) ≤ 1/3400 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have eq : 1/log x = (1/(log x-1))/(1+1/(log x-1)) := by
    field_simp
    ring
  have result := normalized (by norm_num : (87:ℝ) ≤ 716) (by norm_num : (24:ℝ) ≤ 956)
    (by positivity) (by positivity) hu hv eq
    (div_nonneg (mul_nonneg ht.le (nonneg x)) xp.le) hi lo
  apply check550.trans
  convert result using 1
  · rfl
  field_simp
  ring

#print axioms benchmark
end
end Stability
