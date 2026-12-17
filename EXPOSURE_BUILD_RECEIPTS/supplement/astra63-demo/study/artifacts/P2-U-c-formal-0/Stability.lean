import Mathlib

noncomputable section
open Real
namespace Stability
set_option maxHeartbeats 2000000

def H (u t : ℝ) := t^5+t^4+2*t^3+6*t^2+24*t+u
def P (L z : ℝ) := (L-206)*z+(5*L-311)*z^2+(10*L-272)*z^3+
  (10*L-126)*z^4+(5*L-24)*z^5+L*z^6
def Q (U z : ℝ) := (72+2*U)*z+(132+2*U)*z^2+(288+4*U)*z^3+
  (576+12*U)*z^4+48*U*z^5+U^2*z^6
def D (L U t : ℝ) := t^5*H (-L) (t-1)/(t-1)^6 - H U t ^ 2/t^6

theorem identity (L U t : ℝ) (ht : 1 < t) :
    D L U t = 1 - P L (1/(t-1)) - Q U (1/t) := by
  have hr : 0 < t-1 := by linarith
  have hp : 0 < t := by linarith
  have a : t^5*H (-L) (t-1)/(t-1)^6 =
      t^4+2*t^3+5*t^2+16*t+65-P L (1/(t-1)) := by
    unfold H P
    field_simp
    ring
  have b : H U t ^ 2/t^6 = t^4+2*t^3+5*t^2+16*t+64+Q U (1/t) := by
    unfold H Q
    field_simp
    ring
  unfold D
  rw [a,b]
  ring

theorem endpoint {L U T t : ℝ} (hl : 206 ≤ L) (hu : 0 ≤ U)
    (hT : 1 < T) (ht : T ≤ t) : D L U T ≤ D L U t := by
  have ht' := lt_of_lt_of_le hT ht
  rw [identity _ _ _ hT, identity _ _ _ ht']
  have hp : 0 < T := by linarith
  have hr : 0 < T-1 := by linarith
  have hs : 0 < t-1 := by linarith
  have h : 0 < t := by linarith
  have hL : 0 ≤ L := by linarith
  have ha : 1/(t-1) ≤ 1/(T-1) := one_div_le_one_div_of_le hr (by linarith)
  have hb : 1/t ≤ 1/T := one_div_le_one_div_of_le hp ht
  unfold P Q
  gcongr <;> linarith

def W (u x : ℝ) := x * H u (log x) / (log x)^6
def Y (f : ℝ → ℝ) (x : ℝ) :=
  (log x)^6/x^2*(exp 1*x/log x*f (x/exp 1) - (f x)^2)

theorem transfer {L U T x : ℝ} {f : ℝ → ℝ} (hl : 206 ≤ L) (hu : 0 ≤ U)
    (hT : 1 < T)
    (env : ∀ y : ℝ, exp (T-1) ≤ y → W (-L) y < f y ∧ f y < W U y)
    (hx : exp T ≤ x) (hf : 0 ≤ f x) : D L U T < Y f x := by
  have xp := lt_of_lt_of_le (exp_pos T) hx
  have ht : T ≤ log x := (le_log_iff_exp_le xp).2 hx
  have hp : 0 < log x := by linarith
  have hr : 0 < log x - 1 := by linarith
  have he := exp_pos 1
  have a := (env (x/exp 1) (by rw [exp_sub]; exact div_le_div_of_nonneg_right hx he.le)).1
  have b := (env x (le_trans (exp_le_exp.mpr (by linarith)) hx)).2
  apply lt_of_le_of_lt (endpoint hl hu hT ht)
  have eq : D L U (log x) =
      (log x)^6/x^2*(exp 1*x/log x*W (-L) (x/exp 1) - W U x ^ 2) := by
    unfold W D
    rw [log_div xp.ne' he.ne', log_exp]
    field_simp
  rw [eq]
  unfold Y
  apply mul_lt_mul_of_pos_left _ (by positivity)
  exact sub_lt_sub (mul_lt_mul_of_pos_left a (by positivity))
    (pow_lt_pow_left₀ b hf (by decide))

def Bracket (p : ℝ → ℝ) :=
  ∀ y : ℝ, exp 4096 ≤ y → W 112 y < p y ∧ p y < W 129 y

theorem budget {B x : ℝ} {f p : ℝ → ℝ} (hb : 318 ≤ B)
    (br : Bracket p)
    (err : ∀ y : ℝ, exp 4096 ≤ y → |f y - p y| ≤ B*y/(log y)^6)
    (hx : exp 4097 ≤ x) (hf : 0 ≤ f x) :
    D (B-112) (129+B) 4097 < Y f x := by
  refine transfer (by linarith) (by linarith) (by norm_num) ?_ hx hf
  intro y hy
  norm_num at hy
  obtain ⟨a,b⟩ := br y hy
  obtain ⟨d,e⟩ := abs_le.mp (err y hy)
  have i : W (-(B-112)) y = W 112 y - B*y/(log y)^6 := by
    unfold W H
    ring
  have j : W (129+B) y = W 129 y + B*y/(log y)^6 := by
    unfold W H
    ring
  rw [i,j]
  constructor <;> linarith

theorem benchmark {x : ℝ} {f p : ℝ → ℝ} (br : Bracket p)
    (err : ∀ y : ℝ, exp 4096 ≤ y → |f y - p y| ≤ 950*y/(log y)^6)
    (hx : exp 4097 ≤ x) (hf : 0 ≤ f x) :
    301034/1000000 < Y f x := by
  apply lt_trans _ (budget (B := 950) (by norm_num) br err hx hf)
  norm_num [D,H]

#print axioms endpoint
#print axioms transfer
#print axioms budget
#print axioms benchmark

def loss (U c z w : ℝ) :=
  c*((1+z)^5+2*(1+w+2*w^2+6*w^3+24*w^4+U*w^5))+c^2*w^4

theorem mixed_id (L U c t : ℝ) (ht : 1 < t) :
    D (L+c*(t-1)) (U+c*t) t = D L U t - loss U c (1/(t-1)) (1/t) := by
  have hr : 0 < t-1 := by linarith
  have hp : 0 < t := by linarith
  unfold D loss H
  field_simp
  ring

theorem mixed_endpoint {L U c T t : ℝ} (hl : 206 ≤ L) (hu : 0 ≤ U)
    (hc : 0 ≤ c) (hT : 1 < T) (ht : T ≤ t) :
    D (L+c*(T-1)) (U+c*T) T ≤ D (L+c*(t-1)) (U+c*t) t := by
  have ht' := lt_of_lt_of_le hT ht
  rw [mixed_id _ _ _ _ hT, mixed_id _ _ _ _ ht']
  apply sub_le_sub (endpoint hl hu hT ht)
  have hp : 0 < T := by linarith
  have hr : 0 < T-1 := by linarith
  have hs : 0 < t-1 := by linarith
  have h : 0 < t := by linarith
  have ha : 1/(t-1) ≤ 1/(T-1) := one_div_le_one_div_of_le hr (by linarith)
  have hb : 1/t ≤ 1/T := one_div_le_one_div_of_le hp ht
  unfold loss
  gcongr

#print axioms mixed_endpoint
end Stability
