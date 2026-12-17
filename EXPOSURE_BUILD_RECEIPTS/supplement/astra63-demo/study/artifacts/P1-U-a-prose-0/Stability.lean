import Mathlib
set_option maxHeartbeats 2000000
noncomputable section
open Real
namespace Stability
def P (u : ℝ) := 1+u+2*u^2+6*u^3+24*u^4
def R (q : ℝ) := 65*q+49*q^2+38*q^3+30*q^4+24*q^5
def H (c u : ℝ) := 72+132*u+288*u^2+576*u^3+2*c*P u+c^2*u^5
def D (b c u q : ℝ) := H c u+b*q^6-R q
lemma shifted (u q : ℝ) (hq : q = 1+u*q) :
    q*P (u*q) = 1+2*u+5*u^2+16*u^3+65*u^4+u^5*R q := by
  unfold P R
  linear_combination (1 + u*(2+q) + u^2*(5+3*q+2*q^2) +
    u^3*(16+11*q+8*q^2+6*q^3) +
    u^4*(65+49*q+38*q^2+30*q^3+24*q^4)) * hq
lemma dmono {b c u q a Q : ℝ} (hb : 206 ≤ b) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hq : 1 ≤ q) (ha : u ≤ a) (hQ : q ≤ Q) :
    D b c u q ≤ D b c a Q := by
  have pos : 0 ≤ q := by linarith
  have posQ := pos.trans hQ
  have cmp (i j : ℕ) : q^i*(q^j-1) ≤ Q^i*(Q^j-1) := by
    have hj := one_le_pow₀ hq (n := j)
    gcongr
  have hH : H c u ≤ H c a := by unfold H P; gcongr
  have rem : (b-206)*q^6 ≤ (b-206)*Q^6 := by gcongr
  unfold D R
  linarith only [hH, rem, cmp 1 5, cmp 2 4, cmp 3 3, cmp 4 2, cmp 5 1]

theorem endpoint {b c u q a Q z w : ℝ} (hb : 206 ≤ b) (hc : 0 ≤ c)
    (hu : 0 < u) (hq : 1 ≤ q) (ha : u ≤ a) (hQ : q ≤ Q)
    (eq : q = 1+u*q)
    (low : P (u*q)-b*(u*q)^5 ≤ w)
    (nn : 0 ≤ z) (high : z ≤ P u+c*u^5) :
    1-a*D b c a Q ≤ (q*w-z^2)/u^4 := by
  have hd : 0 ≤ D b c 0 1 := by unfold D H R P; nlinarith
  have hdu := hd.trans (dmono hb hc le_rfl le_rfl hu.le hq)
  have hh := dmono hb hc hu.le hq ha hQ
  have qp : 0 ≤ q := by linarith
  have ap := hu.trans_le ha
  calc
    _ ≤ 1-u*D b c u q := by gcongr
    _ = (q*(P (u*q)-b*(u*q)^5)-(P u+c*u^5)^2)/u^4 := by
      apply (eq_div_iff (by positivity : u^4 ≠ 0)).2
      rw [mul_sub, shifted u q eq]
      unfold D H P
      ring
    _ ≤ _ := by gcongr

def F (f : ℝ → ℝ) (t : ℝ) := t*f (exp t)/exp t
def Y (f : ℝ → ℝ) (x : ℝ) :=
  (log x)^6/x^2*(exp 1*x/log x*f (x/exp 1)-f x^2)
theorem transfer {A b c : ℝ} (hA : 0 < A) (hb : 206 ≤ b) (hc : 0 ≤ c)
    (f : ℝ → ℝ) (nn : ∀ y, 0 ≤ f y)
    (env : ∀ s, A ≤ s →
      P (1/s)-b*(1/s)^5 ≤ F f s ∧ F f s ≤ P (1/s)+c*(1/s)^5)
    (x : ℝ) (hx : exp (A+1) ≤ x) :
    1-1/(A+1)*D b c (1/(A+1)) ((A+1)/A) ≤ Y f x := by
  have xp := lt_of_lt_of_le (exp_pos _) hx
  set t := log x with ht
  have h : A+1 ≤ t := (le_log_iff_exp_le xp).2 hx
  have tp : 0 < t := by linarith
  have sp : 0 < t-1 := by linarith
  have e : t/(t-1) = 1+1/t*(t/(t-1)) := by field_simp; ring
  have hq : 1 ≤ t/(t-1) := (one_le_div sp).2 (by linarith)
  have hQ : t/(t-1) ≤ (A+1)/A := by
    rw [div_le_div_iff₀ sp hA]; nlinarith
  have low := (env (t-1) (by linarith)).1
  have high := (env t (by linarith)).2
  rw [show 1/(t-1) = 1/t*(t/(t-1)) by field_simp] at low
  have nz : 0 ≤ F f t := div_nonneg (mul_nonneg tp.le (nn _)) (exp_pos _).le
  refine (endpoint hb hc (by positivity : 0 < 1/t) hq
    (one_div_le_one_div_of_le (by positivity) h) hQ e low nz high).trans_eq ?_
  unfold F Y
  rw [← ht, exp_sub, show exp t = x from exp_log xp]
  field_simp

def S (x : ℝ) :=
  let t := log x
  x*(1/t+1/t^2+2/t^3+6/t^4+24/t^5)
def Bracket (p : ℝ → ℝ) : Prop :=
  ∀ x, exp 3400 ≤ x →
    S x - 166*x/(log x)^6 < p x ∧ p x < S x + 406*x/(log x)^6
def Close (B : ℝ) (p f : ℝ → ℝ) : Prop :=
  ∀ x, exp 3400 ≤ x → |f x-p x| ≤ B*x/(log x)^6

theorem robust {B : ℝ} (hB : 40 ≤ B) {p f : ℝ → ℝ}
    (hp : Bracket p) (nn : ∀ y, 0 ≤ f y) (hf : Close B p f)
    (x : ℝ) (hx : exp 3401 ≤ x) :
    1-1/3401*D (166+B) (406+B) (1/3401) (3401/3400) ≤ Y f x := by
  rw [show (3401 : ℝ) = 3400+1 by norm_num] at hx ⊢
  apply transfer (by norm_num) (by linarith) (by linarith) f nn _ x hx
  intro s hs
  have h := exp_le_exp.mpr hs
  have h1 := hp _ h
  have h2 := abs_le.mp (hf _ h)
  unfold S at h1
  simp only [log_exp] at h1 h2
  have sp : 0 < s := by linarith
  have conv (k : ℝ) :
      (P (1/s)+k*(1/s)^5)*exp s/s =
        exp s*(1/s+1/s^2+2/s^3+6/s^4+24/s^5)+k*(exp s/s^6) := by
    unfold P
    field_simp
  unfold F
  rw [le_div_iff₀ (exp_pos s), div_le_iff₀ (exp_pos s), mul_comm s (f _),
    ← div_le_iff₀ sp, ← le_div_iff₀ sp, sub_eq_add_neg, ← neg_mul, conv, conv]
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  constructor <;> linarith

theorem benchmark {p f : ℝ → ℝ}
    (hp : Bracket p) (nn : ∀ y, 0 ≤ f y) (hf : Close 550 p f)
    (x : ℝ) (hx : exp 3401 ≤ x) : 905/3401 < Y f x := by
  refine lt_of_lt_of_le ?_ (robust (by norm_num) hp nn hf x hx)
  norm_num [D,H,P,R]

theorem extended {p f : ℝ → ℝ}
    (hp : Bracket p) (nn : ∀ y, 0 ≤ f y) (hf : Close 624 p f)
    (x : ℝ) (hx : exp 3401 ≤ x) : 1/5 < Y f x := by
  refine lt_of_lt_of_le ?_ (robust (by norm_num) hp nn hf x hx)
  norm_num [D,H,P,R]

#print axioms transfer
#print axioms benchmark
#print axioms extended
end Stability
