import Mathlib

noncomputable section
open Real
namespace Stability
set_option maxHeartbeats 2000000

def B (s : ℝ) := s^5+s^4+2*s^3+6*s^2+24*s
def R (w : ℝ) := 517*w^4+583*w^3+398*w^2+150*w+24
def D (t : ℝ) := 132*t^4+288*t^3+576*t^2
def N (t l u : ℝ) :=
  t^6 * (B (t-1)+l)/(t-1)^6 - (B t+u)^2/t^5

theorem expand (t l u : ℝ) (ht : 4097 ≤ t) :
    N t l u - t - (134+l-2*u) =
      R (t-1)/(t-1)^5 - D t/t^5 + ((t/(t-1))^6-1)*l -
      2*(B t/t^5-1)*u - u^2/t^5 := by
  have h : 0 < t-1 := by linarith
  have h' : 0 < t := by linarith
  unfold N B R D
  field_simp
  ring

theorem bounds (t : ℝ) (ht : 4097 ≤ t) :
    R (t-1)/(t-1)^5 < 1/2 ∧ D t/t^5 < 1/2 ∧
    0 < (t/(t-1))^6-1 ∧ ((t/(t-1))^6-1)*t < 7 ∧
    0 < 2*(B t/t^5-1) ∧ 2*(B t/t^5-1)*t < 5/2 ∧
    t^2/t^5 < 1/2 := by
  obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le ht
  have h : 0 < 4097+y-1 := by linarith
  unfold R D B
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    field_simp
    rw [← sub_pos]
    ring_nf
    positivity

theorem local_error {t l u : ℝ} (ht : 4097 ≤ t) (hl : |l| ≤ t) (hu : |u| ≤ t) :
    |N t l u - t - (134+l-2*u)| < 11 := by
  have hw : 0 < t-1 := by linarith
  have hp : 0 < t := by linarith
  obtain ⟨hr, hd, hA, hAt, hB, hBt, hs⟩ := bounds t ht
  have ha := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hl hA.le) hAt
  have hb := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu hB.le) hBt
  rw [← abs_of_pos hA, ← abs_mul, abs_lt] at ha
  rw [← abs_of_pos hB, ← abs_mul, abs_lt] at hb
  have hsq : u^2 ≤ t^2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hc := lt_of_le_of_lt (div_le_div_of_nonneg_right hsq (by positivity)) hs
  have hr' : 0 < R (t-1)/(t-1)^5 := by unfold R; positivity
  have hd' : 0 < D t/t^5 := by unfold D; positivity
  have hc' : 0 ≤ u^2/t^5 := by positivity
  rw [expand t l u ht, abs_lt]
  constructor <;> linarith

def S (x : ℝ) := x * B (log x) / (log x)^6
def Y (f : ℝ → ℝ) (x : ℝ) :=
  (log x)^6/x^2 * ((exp 1*x/log x)*f (x/exp 1) - f x^2)
def coeff (f : ℝ → ℝ) (x : ℝ) :=
  (log x)^6*f x/x - B (log x)

theorem norm_eq (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) (ht : 4097 ≤ log x) :
    log x * Y f x = N (log x) (coeff f (x/exp 1)) (coeff f x) := by
  have hw : 0 < log x-1 := by linarith
  have hp : 0 < log x := by linarith
  unfold N Y coeff
  rw [Real.log_div hx.ne' (Real.exp_pos _).ne', Real.log_exp]
  simp only [add_sub_cancel]
  field_simp

def Bracket (p : ℝ → ℝ) : Prop :=
  ∀ x ≥ exp 4096, S x + 112*x/(log x)^6 < p x ∧ p x < S x + 129*x/(log x)^6

theorem brackets {p : ℝ → ℝ} (h : Bracket p) {x : ℝ} (hx : exp 4096 ≤ x) :
    112 < coeff p x ∧ coeff p x < 129 := by
  have hx' := lt_of_lt_of_le (exp_pos _) hx
  have hlog : 4096 ≤ log x := (Real.le_log_iff_exp_le hx').mpr hx
  have hp : 0 < log x := by linarith
  obtain ⟨a,b⟩ := h x hx
  unfold S at a b
  unfold coeff
  field_simp at a b ⊢
  constructor <;> linarith

theorem transfer {p : ℝ → ℝ} (h : Bracket p) (f : ℝ → ℝ)
    {x : ℝ} (hx : exp 4097 ≤ x)
    (hl : |coeff f (x/exp 1) - coeff p (x/exp 1)| ≤ log x - 129)
    (hu : |coeff f x - coeff p x| ≤ log x - 129) :
    let v := log x * (Y f x - 1) - (coeff f (x/exp 1) - coeff p (x/exp 1))
             + 2 * (coeff f x - coeff p x);
    -23 < v ∧ v < 50 := by
  have hx' := lt_of_lt_of_le (exp_pos _) hx
  have ht := (Real.le_log_iff_exp_le hx').mpr hx
  have hw : exp 4096 ≤ x/exp 1 := by
    rw [le_div_iff₀ (exp_pos _), ← exp_add]
    norm_num
    exact hx
  have hp := brackets h hw
  have hq := brackets h ((exp_le_exp.mpr (by norm_num : (4096:ℝ) ≤ 4097)).trans hx)
  rw [abs_le] at hl hu
  have hs := local_error (l := coeff f (x/exp 1)) (u := coeff f x) ht
    (abs_le.mpr (by constructor <;> linarith)) (abs_le.mpr (by constructor <;> linarith))
  rw [← norm_eq f hx' ht, abs_lt] at hs
  dsimp
  constructor <;> linarith

theorem scale {f p : ℝ → ℝ} {x H : ℝ} (hx : exp 4096 ≤ x)
    (hb : |f x - p x| ≤ H*x/(log x)^6) :
    |coeff f x - coeff p x| ≤ H := by
  have hx' := lt_of_lt_of_le (exp_pos _) hx
  have hlog := (Real.le_log_iff_exp_le hx').mpr hx
  have hp : 0 < log x := by linarith
  unfold coeff
  rw [sub_sub_sub_cancel_right, ← sub_div, ← mul_sub, abs_div, abs_mul,
    abs_of_pos hx', abs_of_pos (show 0 < log x ^ 6 by positivity)]
  field_simp at hb ⊢
  linarith

theorem robust {p f : ℝ → ℝ} (h : Bracket p) {H T : ℝ}
    (hh : 0 ≤ H) (hT : 4097 ≤ T) (hb : 129+H ≤ T)
    (hf : ∀ z ≥ exp (T-1), |f z - p z| ≤ H*z/(log z)^6)
    {x : ℝ} (hx : exp T ≤ x) :
    1-(23+3*H)/T < Y f x := by
  have hx' := lt_of_lt_of_le (exp_pos _) hx
  have ht := (Real.le_log_iff_exp_le hx').mpr hx
  have hw : exp (T-1) ≤ x/exp 1 := by rw [exp_sub]; gcongr
  have hv : exp (T-1) ≤ x := (exp_le_exp.mpr (by linarith : T-1 ≤ T)).trans hx
  have hi : exp 4096 ≤ exp (T-1) := exp_le_exp.mpr (by linarith)
  have a := scale (hi.trans hw) (hf _ hw)
  have b := scale (hi.trans hv) (hf _ hv)
  have hc : H ≤ log x - 129 := by linarith
  have he := (transfer h f ((exp_le_exp.mpr hT).trans hx) (a.trans hc) (b.trans hc)).1
  rw [abs_le] at a b
  have hp : 0 < T := by linarith
  apply lt_of_le_of_lt (sub_le_sub_left
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ 23+3*H) hp ht) 1)
  rw [sub_lt_comm, lt_div_iff₀ (hp.trans_le ht)]
  linarith

theorem benchmark {p f : ℝ → ℝ} (h : Bracket p)
    (hf : ∀ z ≥ exp 4096, |f z - p z| ≤ 950*z/(log z)^6)
    {x : ℝ} (hx : exp 4097 ≤ x) :
    1224/4097 < Y f x := by
  have r := robust h (H := 950) (f := f) (by norm_num) le_rfl
    (by norm_num) (by norm_num; exact hf) hx
  norm_num at r ⊢
  exact r

#print axioms local_error
#print axioms transfer
#print axioms robust
#print axioms benchmark
end Stability
