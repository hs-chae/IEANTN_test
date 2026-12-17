import Mathlib

namespace Stability
open Real
noncomputable section
set_option maxHeartbeats 2000000

def p (k s : ℝ) : ℝ :=
  (s^5+s^4+2*s^3+6*s^2+24*s+k)/s^6

def H (t D U : ℝ) : ℝ := t^5*p (-D) (t-1)-t^6*p U t ^ 2

def C (r : ℝ) := 65*r^5+49*r^4+38*r^3+30*r^2+24*r
def Q (U z : ℝ) := 72+2*U+(132+2*U)*z+(288+4*U)*z^2+
  (576+12*U)*z^3+48*U*z^4+U^2*z^5

theorem factor {t : ℝ} (ht : 1 < t) (D U : ℝ) :
    H t D U = 1 - 1/t*((D-C (1-1/t))/(1-1/t)^6 + Q U (1/t)) := by
  have h : 0 < t := by linarith
  have h1 : 0 < t-1 := by linarith
  have h2 : 0 < 1-1/t := sub_pos.mpr ((div_lt_one h).mpr ht)
  unfold H p C Q
  field_simp
  ring

theorem endpoint {t T D U : ℝ} (hT : 1 < T) (ht : T ≤ t)
    (hd : 206 ≤ D) (hu : 0 ≤ U) : H T D U ≤ H t D U := by
  have h : 1 < t := hT.trans_le ht
  have a : 0 < T := by linarith
  have b : 0 < t := by linarith
  have f : 1/t ≤ 1/T := by gcongr
  have g : 0 < 1-1/T := sub_pos.mpr ((div_lt_one a).mpr hT)
  have i : 0 < 1-1/t := sub_pos.mpr ((div_lt_one b).mpr h)
  have cm : ∀ {v w : ℝ}, 0 < v → v ≤ w → C v ≤ C w := by
    intro v w hv hw
    unfold C
    gcongr
  have j : C (1-1/T) ≤ C (1-1/t) := cm g (by linarith)
  have k : C (1-1/t) ≤ D := calc
    _ ≤ C 1 := cm i (sub_le_self _ (by positivity))
    _ = 206 := by norm_num [C]
    _ ≤ D := hd
  have l := sub_nonneg.mpr k
  have m := sub_nonneg.mpr (j.trans k)
  have q : Q U (1/t) ≤ Q U (1/T) := by unfold Q; gcongr
  have qp : 0 ≤ Q U (1/T) := by unfold Q; positivity
  have qp' : 0 ≤ Q U (1/t) := by unfold Q; positivity
  rw [factor hT, factor h]
  gcongr

theorem check950 : 30103/100000 < H 4097 838 1079 := by norm_num [H,p]

def S (x : ℝ) := x*(1/log x + 1/log x^2 + 2/log x^3 + 6/log x^4 + 24/log x^5)
def Y (f : ℝ → ℝ) (x : ℝ) :=
  (log x)^6/x^2 * (exp 1*x/log x*f (x/exp 1) - f x ^ 2)

def Bracket (g : ℝ → ℝ) (A a b : ℝ) : Prop :=
  ∀ y, exp A ≤ y → S y + a*y/(log y)^6 < g y ∧ g y < S y + b*y/(log y)^6

theorem translate {y : ℝ} (h : 0 < log y) (k : ℝ) :
    y * p k (log y) = S y + k*y/(log y)^6 := by
  unfold p S
  field_simp

theorem robust {g f : ℝ → ℝ} {A a b B D U T x : ℝ}
    (given : Bracket g A a b)
    (nonneg : ∀ y, 0 < y → 0 ≤ f y)
    (err : ∀ y, exp A ≤ y → |f y - g y| ≤ B*y/(log y)^6)
    (hd : 206 ≤ D) (hu : 0 ≤ U) (dm : B-a ≤ D) (um : b+B ≤ U)
    (hT : 1 < T) (hA : A ≤ T-1) (hx : exp T ≤ x) :
    H T D U < Y f x := by
  have px := (exp_pos T).trans_le hx
  have pe := exp_pos 1
  have py := div_pos px pe
  have t : T ≤ log x := (le_log_iff_exp_le px).mpr hx
  have lx : 0 < log x := by linarith
  have shift : log (x/exp 1) = log x - 1 := by
    rw [log_div px.ne' pe.ne', log_exp]
  have ly : 0 < log (x/exp 1) := by linarith
  have ax : exp A ≤ x := (le_log_iff_exp_le px).mp (by linarith)
  have ay : exp A ≤ x/exp 1 := (le_log_iff_exp_le py).mp (by linarith)
  have lower : (x/exp 1)*p (-D) (log x-1) < f (x/exp 1) := by
    rw [← shift, translate ly]
    have c := mul_le_mul_of_nonneg_right dm
      (show 0 ≤ (x/exp 1)/(log (x/exp 1))^6 by positivity)
    have h := (abs_le.mp (err _ ay)).1
    have w := (given _ ay).1
    simp only [div_eq_mul_inv] at c h w ⊢
    linarith only [c,h,w]
  have upper : f x < x*p U (log x) := by
    rw [translate lx]
    have c := mul_le_mul_of_nonneg_right um
      (show 0 ≤ x/(log x)^6 by positivity)
    have h := (abs_le.mp (err _ ax)).2
    have w := (given _ ax).2
    simp only [div_eq_mul_inv] at c h w ⊢
    linarith only [c,h,w]
  apply lt_of_le_of_lt (endpoint hT t hd hu)
  have eq : H (log x) D U = (log x)^6/x^2 *
      (exp 1*x/log x*((x/exp 1)*p (-D) (log x-1)) - (x*p U (log x))^2) := by
    unfold H
    field_simp
  rw [eq]
  unfold Y
  have fp := nonneg x px
  gcongr

def primes (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊

theorem benchmark (input : Bracket primes 4096 112 129)
    {f : ℝ → ℝ} (hf : ∀ y, 0 < y → 0 ≤ f y)
    (err : ∀ y, exp 4096 ≤ y → |f y - primes y| ≤ 950*y/(log y)^6)
    {x : ℝ} (hx : exp 4097 ≤ x) : 30103/100000 < Y f x :=
  check950.trans (robust input hf err (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx)

theorem table :
    20065/100000 < H 4097 975 1216 ∧
    61/100000 < H 4097 1248 1489 ∧
    H 4097 821 1062 < 31350/100000 ∧
    H 4097 976 1217 < 19993/100000 ∧
    H 4097 1249 1490 < 0 := by norm_num [H,p]

#print axioms robust
#print axioms benchmark
#print axioms table

end
end Stability
