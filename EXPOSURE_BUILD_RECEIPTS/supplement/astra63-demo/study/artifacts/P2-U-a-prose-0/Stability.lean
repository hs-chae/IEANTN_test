import Mathlib

set_option maxHeartbeats 2000000
noncomputable section
namespace Stability
open Real

def P (k u : ℝ) := 1+u+2*u^2+6*u^3+24*u^4+k*u^5
def R (a v : ℝ) := (a-206)+(6*a-517)*v+(15*a-583)*v^2+
  (20*a-398)*v^3+(15*a-150)*v^4+(6*a-24)*v^5+a*v^6
def B (h u : ℝ) := 72+2*h+(132+2*h)*u+(288+4*h)*u^2+
  (576+12*h)*u^3+48*h*u^4+h^2*u^5
def D (a h u : ℝ) := 1-u*(R a (u/(1-u))+B h u)

theorem expandD (a h u : ℝ) (hu : 0 < u) (h1 : u < 1) :
    D a h u = (P (-a) (u/(1-u))/(1-u) - P h u ^ 2)/u^4 := by
  have hp : 0 < 1-u := by linarith
  unfold D R B P
  field_simp
  ring

theorem monoD {a h u w : ℝ} (ha : 206 ≤ a) (hh : 0 ≤ h)
    (hu : 0 < u) (huw : u ≤ w) (hw : w < 1) : D a h w ≤ D a h u := by
  have h0 : 0 < w := hu.trans_le huw
  have p : 0 < 1-w := by linarith
  have q : 0 < 1-u := by linarith
  have hv : u/(1-u) ≤ w/(1-w) := by gcongr
  have c : 0 ≤ a := by linarith
  have c0 : 0 ≤ a-206 := by linarith
  have c1 : 0 ≤ 6*a-517 := by linarith
  have c2 : 0 ≤ 15*a-583 := by linarith
  have c3 : 0 ≤ 20*a-398 := by linarith
  have c4 : 0 ≤ 15*a-150 := by linarith
  have c5 : 0 ≤ 6*a-24 := by linarith
  unfold D R B
  gcongr

def Y (f : ℝ → ℝ) (x : ℝ) :=
  log x ^ 6 / x ^ 2 * (exp 1*x/log x * f (x/exp 1) - f x ^ 2)

theorem transfer {f : ℝ → ℝ} {a h T : ℝ}
    (ha : 206 ≤ a) (hh : 0 ≤ h) (ht : 1 < T)
    (lo : ∀ y : ℝ, exp (T-1) ≤ y →
      y / log y * P (-a) (1/log y) < f y)
    (hi : ∀ y : ℝ, exp (T-1) ≤ y →
      f y < y / log y * P h (1/log y))
    {x : ℝ} (hx : exp T ≤ x) (hf : 0 ≤ f x) :
    D a h (1/T) < Y f x := by
  have xp := (exp_pos T).trans_le hx
  have tx := (le_log_iff_exp_le xp).mpr hx
  have tp : 0 < T := by linarith
  have lp : 0 < log x := tp.trans_le tx
  have lm : 0 < log x - 1 := by linarith
  have L := lo (x/exp 1) (by rw [exp_sub]; gcongr)
  rw [log_div xp.ne' (exp_pos 1).ne', log_exp] at L
  have H := hi x (by exact le_trans (exp_le_exp.mpr (by linarith : T-1 ≤ T)) hx)
  have um : 1/T < 1 := by rw [div_lt_iff₀ tp]; linarith
  have up : 0 < 1/log x := by positivity
  have uw : 1/log x ≤ 1/T := by gcongr
  refine lt_of_le_of_lt (monoD ha hh up uw um) ?_
  rw [expandD a h _ up (uw.trans_lt um)]
  unfold Y
  apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left
    (sub_lt_sub (mul_lt_mul_of_pos_left L (by positivity : 0 < exp 1*x/log x))
      (pow_lt_pow_left₀ H hf (by decide : (2 : ℕ) ≠ 0)))
    (by positivity : 0 < log x ^ 6 / x ^ 2))
  rw [show 1/log x / (1-1/log x) = 1/(log x-1) by field_simp]
  have z : 0 < 1-1/log x := by linarith
  field_simp

theorem test : (301034:ℝ)/1000000 < D (950-112) (950+129) (1/4097) := by
  norm_num [D,R,B]

def S (x : ℝ) := x/log x + x/log x^2 + 2*x/log x^3 +
  6*x/log x^4 + 24*x/log x^5

lemma S_add (x k : ℝ) (hx : 0 < log x) :
    x/log x * P k (1/log x) = S x + k*x/log x^6 := by
  unfold P S
  field_simp

def Bracket (g : ℝ → ℝ) (A L H : ℝ) :=
  ∀ x : ℝ, exp A ≤ x → S x + L*x/log x^6 < g x ∧ g x < S x + H*x/log x^6

theorem robust {A L H T l r : ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (hT : A+1 ≤ T)
    (ha : 206 ≤ l-L) (hh : 0 ≤ H+r)
    (br : Bracket g A L H)
    (err : ∀ y : ℝ, exp A ≤ y → -(l*y/log y^6) ≤ f y-g y ∧
      f y-g y ≤ r*y/log y^6)
    {x : ℝ} (hx : exp T ≤ x) (hf : 0 ≤ f x) :
    D (l-L) (H+r) (1/T) < Y f x := by
  have sub : ∀ y : ℝ, exp (T-1) ≤ y → exp A ≤ y :=
    fun _ e => (exp_le_exp.mpr (by linarith : A ≤ T-1)).trans e
  have pos : ∀ y : ℝ, exp A ≤ y → 0 < log y :=
    fun _ e => hA.trans_le ((le_log_iff_exp_le ((exp_pos A).trans_le e)).mpr e)
  refine transfer ha hh (by linarith) ?_ ?_ hx hf
  · intro y e
    have d := sub y e
    rw [S_add _ _ (pos y d), neg_sub, sub_mul, sub_div]
    linarith only [(br y d).1, (err y d).1]
  · intro y e
    have d := sub y e
    rw [S_add _ _ (pos y d), add_mul, add_div]
    linarith only [(br y d).2, (err y d).2]

def piCount (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊

theorem benchmark (given : Bracket piCount 4096 112 129)
    (f : ℝ → ℝ) (nn : ∀ y > 0, 0 ≤ f y)
    (err : ∀ y : ℝ, exp 4096 ≤ y → |f y - piCount y| ≤ 950*y/log y^6)
    (x : ℝ) (hx : exp 4097 ≤ x) :
    (301034:ℝ)/1000000 < Y f x := by
  apply test.trans
  rw [add_comm (950 : ℝ) 129]
  exact robust (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    given (fun y hy => abs_le.mp (err y hy)) hx (nn x ((exp_pos _).trans_le hx))

end Stability
#print axioms Stability.robust
#print axioms Stability.benchmark
