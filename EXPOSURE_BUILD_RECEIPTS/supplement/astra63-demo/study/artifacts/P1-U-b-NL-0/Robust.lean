import Mathlib
noncomputable section
open Real
namespace Robust
def p (s : ℝ) := s^5+s^4+2*s^3+6*s^2+24*s
def R (s a b : ℝ) :=
 (s+1)^5*(p s-166-a)/s^6 - (p (s+1)+406+b)^2/(s+1)^6
def D (a b u : ℝ) :=
 (838+a+2*b)*u +
 (5628+11*a+12*b)*u^2 +
 (18410+55*a+32*b)*u^3 +
 (42520+165*a+56*b)*u^4 +
 (84920+330*a+102*b)*u^5 +
 (256828+462*a+880*b+b^2)*u^6 +
 (67660+462*a)*u^7 +
 (50467+330*a)*u^8 +
 (26002+165*a)*u^9 +
 (8860+55*a)*u^10 +
 (1802+11*a)*u^11 +
 (166+a)*u^12

set_option maxHeartbeats 2000000
theorem identity {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    (1+1/s)^6 * R s a b = 1-D a b (1/s) := by
  unfold R D p
  have ht : 0 < s+1 := by positivity
  field_simp
  ring

theorem propagate {A s a b c : ℝ} (hA : 0 < A) (hs : A ≤ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : c ≤ R A a b) :
    c ≤ R s a b := by
  have sp := lt_of_lt_of_le hA hs
  have hi := one_div_le_one_div_of_le hA hs
  have hd : D a b (1/s) ≤ D a b (1/A) := by
    unfold D
    gcongr
  apply le_of_mul_le_mul_left _ (show 0 < (1+1/s)^6 by positivity)
  rw [identity sp]
  calc
    _ ≤ (1+1/A)^6 * c := by gcongr
    _ ≤ (1+1/A)^6 * R A a b := by gcongr
    _ = _ := identity hA a b
    _ ≤ _ := sub_le_sub_left hd 1

def w (x : ℝ) := x / (log x)^6
def S (x : ℝ) := x * (1/log x + 1/(log x)^2 + 2/(log x)^3 +
                        6/(log x)^4 + 24/(log x)^5)
def Y (f : ℝ → ℝ) (x : ℝ) :=
 (log x)^6/x^2 * ((exp 1*x/log x)*f (x/exp 1) - f x ^ 2)

theorem pair {s x u v a b : ℝ} (hs : 0 < s) (hx : 0 < x)
    (hu : (p s-166-a)*(x/exp 1/s^6) < u)
    (hv : v < (p (s+1)+406+b)*(x/(s+1)^6)) (hn : 0 ≤ v) :
    R s a b < (s+1)^6/x^2 * ((exp 1*x/(s+1))*u - v^2) := by
  have ht : 0 < s+1 := by positivity
  rw [mul_sub]
  unfold R
  apply sub_lt_sub
  · convert mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hu
      (show 0 < exp 1*x/(s+1) by positivity))
      (show 0 < (s+1)^6/x^2 by positivity) using 1
    field_simp
  · convert mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hv hn (by decide : 2 ≠ 0))
      (show 0 < (s+1)^6/x^2 by positivity) using 1
    field_simp

def Bracket (P : ℝ → ℝ) (A : ℝ) : Prop :=
  ∀ y : ℝ, exp A ≤ y →
    S y - 166*w y < P y ∧ P y < S y + 406*w y

theorem transfer {A a b c : ℝ} {f P : ℝ → ℝ}
    (hA : 0 < A) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (test : c ≤ R A a b) (br : Bracket P A)
    (nonneg : ∀ y : ℝ, exp A ≤ y → 0 ≤ f y)
    (err : ∀ y : ℝ, exp A ≤ y →
      -a*w y ≤ f y - P y ∧ f y - P y ≤ b*w y)
    {x : ℝ} (hx : exp (A+1) ≤ x) : c < Y f x := by
  have bounds (y : ℝ) (hy : exp A ≤ y) :
      (p (log y)-166-a)*w y < f y ∧ f y < (p (log y)+406+b)*w y := by
    have hlog : A ≤ log y := (le_log_iff_exp_le (lt_of_lt_of_le (exp_pos _) hy)).2 hy
    have hpos := lt_of_lt_of_le hA hlog
    have he : S y = p (log y)*w y := by
      unfold S p w
      field_simp
    obtain ⟨hl, hr⟩ := br y hy
    rw [he] at hl hr
    obtain ⟨el, er⟩ := err y hy
    constructor <;> linarith only [hl,hr,el,er]
  have xp := lt_of_lt_of_le (exp_pos _) hx
  have h1 : exp A ≤ x/exp 1 := by
    rw [le_div_iff₀ (exp_pos _), ← exp_add]
    exact hx
  have h2 : exp A ≤ x :=
    le_trans (exp_le_exp.mpr (by linarith : A ≤ A+1)) hx
  have hs : A ≤ log x - 1 := by
    have := (le_log_iff_exp_le xp).2 hx
    linarith
  have lo := (bounds _ h1).1
  have up := (bounds _ h2).2
  unfold w at lo up
  rw [log_div xp.ne' (exp_pos _).ne', log_exp] at lo
  apply lt_of_le_of_lt (propagate hA hs ha hb hc test)
  have eq := sub_add_cancel (log x) 1
  have step := pair (lt_of_lt_of_le hA hs) xp lo (a := a) (b := b)
    (v := f x) (by rw [eq]; exact up) (nonneg _ h2)
  rw [eq] at step
  exact step

theorem benchmark {P f : ℝ → ℝ} (br : Bracket P 3400)
    (hn : ∀ x : ℝ, exp 3400 ≤ x → 0 ≤ f x)
    (he : ∀ x : ℝ, exp 3400 ≤ x → |f x - P x| ≤ 550*w x)
    {x : ℝ} (hx : exp (3400+1) ≤ x) :
    266182/1000000 < Y f x := by
  refine transfer (a := 550) (b := 550) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [R,p]) br hn ?_ hx
  intro y hy
  simpa only [neg_mul] using (abs_le.mp (he y hy))

theorem checks :
    1/5 < R 3400 624 624 ∧ R 3400 625 625 < 1/5 ∧
    0 < R 3400 851 851 ∧ R 3400 852 852 < 0 := by
  norm_num [R,p]
#print axioms benchmark
#print axioms transfer
#print axioms checks
end Robust
