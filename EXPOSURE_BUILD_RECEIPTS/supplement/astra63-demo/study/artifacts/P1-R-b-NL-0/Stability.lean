import Mathlib

noncomputable section
namespace Stability

def P (u : ℝ) := 1 + u + 2*u^2 + 6*u^3 + 24*u^4
def Q (u b : ℝ) := 72+2*b+(132+2*b)*u+(288+4*b)*u^2+
  (576+12*b)*u^3+48*b*u^4+b^2*u^5
def L (z d : ℝ) := d-206+(6*d-517)*z+(15*d-583)*z^2+
  (20*d-398)*z^3+(15*d-150)*z^4+(6*d-24)*z^5+d*z^6
def C (u z b d : ℝ) := 1-u*(Q u b + L z d)

theorem algebra (u z b d : ℝ) (hu : u = z/(1+z)) (hz : 0 < z) :
    (1+z)*(P z - d*z^5) - (P u + b*u^5)^2 = u^4*C u z b d := by
  have h : (1+z)*(P z - d*z^5) =
      1+2*u+5*u^2+16*u^3+65*u^4-u^5*L z d := by
    rw [hu]
    unfold P L
    field_simp
    ring
  rw [h]
  unfold P C Q
  ring

theorem mono {u z U Z b d : ℝ} (hu : 0 < u) (hz : 0 < z)
    (iu : u ≤ U) (iz : z ≤ Z) (hb : 0 ≤ b) (hd : 206 ≤ d) :
    C U Z b d ≤ C u z b d := by
  have h0 : 0 ≤ d - 206 := by linarith
  have h1 : 0 ≤ 6*d-517 := by linarith
  have h2 : 0 ≤ 15*d-583 := by linarith
  have h3 : 0 ≤ 20*d-398 := by linarith
  have h4 : 0 ≤ 15*d-150 := by linarith
  have h5 : 0 ≤ 6*d-24 := by linarith
  have h6 : 0 ≤ d := by linarith
  have hU := hu.trans_le iu
  have hZ := hz.trans_le iz
  unfold C Q L
  gcongr

open Real
def S (x : ℝ) := x * P (1 / log x) / log x
def E (x : ℝ) := x / (log x)^6
def Y (f : ℝ → ℝ) (x : ℝ) :=
  (log x)^6/x^2 * (exp 1*x/log x*f (x/exp 1) - f x ^ 2)

theorem transfer {x A b d : ℝ} {f : ℝ → ℝ}
    (ha : 0 < A) (hx : exp (A+1) ≤ x)
    (hb : 0 ≤ b) (hd : 206 ≤ d)
    (hn : 0 ≤ f x)
    (hi : f x ≤ S x + b * E x)
    (lo : S (x/exp 1) - d * E (x/exp 1) ≤ f (x/exp 1)) :
    C (1/(A+1)) (1/A) b d ≤ Y f x := by
  have xp := (exp_pos _).trans_le hx
  have ht : A+1 ≤ log x := (le_log_iff_exp_le xp).mpr hx
  have hp : A ≤ log x - 1 := by linarith
  have tp : 0 < log x := by linarith
  have sp := ha.trans_le hp
  have he : log (x/exp 1) = log x - 1 := by
    rw [log_div xp.ne' (exp_pos _).ne', log_exp]
  let u := 1/log x
  let z := 1/(log x-1)
  have uz : u = z/(1+z) := by
    dsimp [u,z]
    field_simp
    ring
  have up : 0 < u := by unfold u; positivity
  have zp : 0 < z := by unfold z; positivity
  refine le_trans (mono up zp (one_div_le_one_div_of_le (by positivity) ht)
    (one_div_le_one_div_of_le ha hp) hb hd) ?_
  have hi' : log x * f x / x ≤ P u + b*u^5 := by
    refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi tp.le) xp.le) (le_of_eq ?_)
    unfold S E u
    field_simp
  have lo' : (1+z)*(P z-d*z^5) ≤ log x * f (x/exp 1) / (x/exp 1) := by
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left lo tp.le) (by positivity))
    unfold S E z
    rw [he]
    field_simp
    ring
  apply le_of_mul_le_mul_left _ (pow_pos up 4)
  rw [← algebra u z b d uz zp]
  refine le_trans (sub_le_sub lo' (pow_le_pow_left₀ (by positivity) hi' 2))
    (le_of_eq ?_)
  unfold Y u
  field_simp

theorem budget {x A a b h : ℝ} {f g : ℝ → ℝ}
    (ha : 0 < A) (hx : exp (A+1) ≤ x)
    (hb : 0 ≤ b+h) (hd : 206 ≤ a+h)
    (hn : 0 ≤ f x)
    (bracket : ∀ y, exp A ≤ y →
      S y - a*E y ≤ g y ∧ g y ≤ S y + b*E y)
    (err : ∀ y, exp A ≤ y → |f y - g y| ≤ h*E y) :
    C (1/(A+1)) (1/A) (b+h) (a+h) ≤ Y f x := by
  have h1 : exp A ≤ x := (exp_le_exp.mpr (by linarith : A ≤ A+1)).trans hx
  have h2 : exp A ≤ x/exp 1 := by
    rw [le_div_iff₀ (exp_pos _), ← exp_add]
    exact hx
  apply transfer ha hx hb hd hn
  · linarith [(bracket _ h1).2, (abs_le.mp (err _ h1)).2]
  · linarith [(bracket _ h2).1, (abs_le.mp (err _ h2)).1]

def primes (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊

theorem benchmark {x : ℝ} {f : ℝ → ℝ}
    (input : ∀ y, exp 3400 ≤ y →
      S y - 166*E y < primes y ∧ primes y < S y + 406*E y)
    (nn : ∀ y, 0 < y → 0 ≤ f y)
    (err : ∀ y, exp 3400 ≤ y → |f y - primes y| ≤ 550*E y)
    (hx : exp 3401 ≤ x) : 266182/1000000 < Y f x := by
  have h := budget (a := 166) (b := 406) (by norm_num : (0:ℝ) < 3400)
    (by norm_num; exact hx : exp (3400+1) ≤ x)
    (h := 550) (by norm_num) (by norm_num)
    (nn x ((exp_pos _).trans_le hx))
    (fun y hy => And.intro (input y hy).1.le (input y hy).2.le) err
  exact lt_of_lt_of_le (by norm_num [C, Q, L]) h

#print axioms Stability.budget
#print axioms Stability.benchmark
end Stability

namespace Stability
noncomputable def bound (h : ℝ) := C (1/3401) (1/3400) (406+h) (166+h)
theorem sensitivity :
    1/5 < bound 624 ∧ bound 625 < 1/5 ∧
    0 < bound 851 ∧ bound 852 < 0 := by
  norm_num [bound, C, Q, L]
#print axioms sensitivity
#print Nat.primeCounting
end Stability
end
