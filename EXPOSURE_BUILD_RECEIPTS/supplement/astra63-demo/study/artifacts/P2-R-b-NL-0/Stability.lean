import Mathlib.Tactic

set_option maxHeartbeats 4000000
namespace Stability
noncomputable section
def P (a s : ℝ) := 1/s+1/s^2+2/s^3+6/s^4+24/s^5+a/s^6
def W (c w : ℝ) :=
  (c-206)*w+(5*c-311)*w^2+(10*c-272)*w^3+(10*c-126)*w^4+(5*c-24)*w^5+c*w^6
def Z (b z : ℝ) :=
  (2*b+72)*z+(2*b+132)*z^2+(4*b+288)*z^3+(12*b+576)*z^4+48*b*z^5+b^2*z^6
def M (t c b : ℝ) := 1-(W c (1/(t-1))+Z b (1/t))
def Y (g : ℝ → ℝ) (t : ℝ) := t^5*g (t-1)-t^6*g t^2
def common (t : ℝ) := t^4+2*t^3+5*t^2+16*t

theorem identity (t c b : ℝ) (ht : 1 < t) :
    t^5*P (-c) (t-1)-t^6*P b t^2 = M t c b := by
  have h : 0 < t := by linarith
  have k : 0 < t-1 := by linarith
  have l : t^5*P (-c) (t-1) = common t + 65 - W c (1/(t-1)) := by
    unfold P common W
    field_simp
    ring
  have r : t^6*P b t^2 = common t + 64 + Z b (1/t) := by
    unfold P common Z
    field_simp
    ring
  rw [l,r]
  unfold M
  ring

theorem mono {T t c b : ℝ} (h : 1 < T) (ht : T ≤ t)
    (hc : 206 ≤ c) (hb : 0 ≤ b) : M T c b ≤ M t c b := by
  have hT : 0 < T := by linarith
  have hs : 0 < T-1 := by linarith
  have hu : 0 < t-1 := by linarith
  have hp : 0 < t := by linarith
  have hw := one_div_le_one_div_of_le hs (sub_le_sub_right ht 1)
  have hz := one_div_le_one_div_of_le hT ht
  have c1 : 0 ≤ c-206 := by linarith
  have c2 : 0 ≤ 5*c-311 := by linarith
  have c3 : 0 ≤ 10*c-272 := by linarith
  have c4 : 0 ≤ 10*c-126 := by linarith
  have c5 : 0 ≤ 5*c-24 := by linarith
  have c6 : 0 ≤ c := by linarith
  unfold M W Z
  gcongr

theorem transfer {g : ℝ → ℝ} {T t c b : ℝ} (h : 1 < T) (ht : T ≤ t)
    (hc : 206 ≤ c) (hb : 0 ≤ b)
    (hl : P (-c) (t-1) ≤ g (t-1)) (hn : 0 ≤ g t) (hr : g t ≤ P b t) :
    M T c b ≤ Y g t := by
  have hp : 0 < t := by linarith
  apply (mono h ht hc hb).trans
  rw [← identity t c b (h.trans_le ht)]
  unfold Y
  gcongr

theorem band {g p : ℝ → ℝ} {B t : ℝ} (ht : 4097 ≤ t) (hB : 318 ≤ B)
    (hp : ∀ s ≥ 4096, P 112 s ≤ p s ∧ p s ≤ P 129 s)
    (he : ∀ s ≥ 4096, |g s - p s| ≤ B/s^6) (hn : 0 ≤ g t) :
    M 4097 (B-112) (B+129) ≤ Y g t := by
  have h : 4096 ≤ t-1 := by linarith
  have k : 4096 ≤ t := by linarith
  apply transfer (by norm_num) ht (by linarith) (by linarith) _ hn
  · calc
      g t ≤ p t + B/t^6 := by linarith [(abs_le.mp (he t k)).2]
      _ ≤ P 129 t + B/t^6 := by gcongr; exact (hp t k).2
      _ = P (B+129) t := by unfold P; ring
  · calc
      P (-(B-112)) (t-1) = P 112 (t-1) - B/(t-1)^6 := by unfold P; ring
      _ ≤ p (t-1) - B/(t-1)^6 := by gcongr; exact (hp (t-1) h).1
      _ ≤ g (t-1) := by linarith [(abs_le.mp (he (t-1) h)).1]

theorem benchmark {g p : ℝ → ℝ} {t : ℝ} (ht : 4097 ≤ t)
    (hp : ∀ s ≥ 4096, P 112 s ≤ p s ∧ p s ≤ P 129 s)
    (he : ∀ s ≥ 4096, |g s - p s| ≤ 950/s^6) (hn : 0 ≤ g t) :
    30103/100000 < Y g t := by
  apply lt_of_lt_of_le _ (band ht (by norm_num) hp he hn)
  norm_num [M,W,Z]

open Real
def scaled (f : ℝ → ℝ) (s : ℝ) := f (exp s) / exp s

theorem original {f p : ℝ → ℝ} (hn : ∀ x > 0, 0 ≤ f x)
    (hp : ∀ x ≥ exp 4096, x * P 112 (log x) < p x ∧ p x < x * P 129 (log x))
    (he : ∀ x ≥ exp 4096, |f x - p x| ≤ 950*x/(log x)^6)
    {x : ℝ} (hx : exp 4097 ≤ x) :
    30103/100000 < (log x)^6/x^2 *
      ((exp 1*x/log x)*f (x/exp 1) - f x^2) := by
  have hx0 : 0 < x := (exp_pos _).trans_le hx
  have ht : 4097 ≤ log x := by
    simpa using log_le_log (exp_pos _) hx
  have ht0 : 0 < log x := by linarith
  have bound : ∀ s ≥ 4096, P 112 s ≤ scaled p s ∧ scaled p s ≤ P 129 s := by
    intro s hs
    have h := hp (exp s) (exp_le_exp.mpr hs)
    rw [log_exp] at h
    unfold scaled
    rw [le_div_iff₀ (exp_pos s), div_le_iff₀ (exp_pos s)]
    constructor <;> linarith
  have err : ∀ s ≥ 4096, |scaled f s - scaled p s| ≤ 950/s^6 := by
    intro s hs
    have h := he (exp s) (exp_le_exp.mpr hs)
    rw [log_exp] at h
    unfold scaled
    rw [← sub_div, abs_div, abs_of_pos (exp_pos s), div_le_iff₀ (exp_pos s)]
    exact h.trans_eq (by ring)
  have h := benchmark ht bound err
    (div_nonneg (hn (exp (log x)) (exp_pos _)) (exp_pos _).le)
  apply h.trans_eq
  unfold Y scaled
  rw [exp_sub, exp_log hx0]
  have h1 := exp_pos 1
  field_simp

#print axioms Stability.transfer
#print axioms Stability.original
end
end Stability
