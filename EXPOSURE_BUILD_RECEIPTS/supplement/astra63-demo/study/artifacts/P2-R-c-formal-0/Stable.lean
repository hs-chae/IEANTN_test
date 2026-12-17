import Mathlib

open Real
namespace Stable
noncomputable section
set_option maxHeartbeats 4000000

def P (a s : ℝ) := s^5+s^4+2*s^3+6*s^2+24*s+a
def D (s L U : ℝ) := (s+1)^5*P L s/s^6-(P U (s+1))^2/(s+1)^6
def W (s : ℝ) := s^5/(s+1)^6

lemma weight {A s : ℝ} (ha : 5 ≤ A) (hs : A ≤ s) : W s ≤ W A := by
  obtain ⟨a, a0, rfl⟩ := exists_nonneg_add_of_le ha
  obtain ⟨b, b0, rfl⟩ := exists_nonneg_add_of_le hs
  unfold W
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg]
  ring_nf
  positivity

def Q (l u z : ℝ) :=
  (l+2*u+324) + (11*l+12*u+2693)*z + (55*l+32*u+11436)*z^2 +
  (165*l+56*u+32633)*z^3 + (330*l+102*u+67892)*z^4 +
  (462*l+u^2+326*u+105506)*z^5 + (462*l+83368)*z^6 +
  (330*l+61687)*z^7 + (165*l+31612)*z^8 + (55*l+10730)*z^9 +
  (11*l+2176)*z^10 + (l+200)*z^11

lemma identityD (s L U : ℝ) (hs : 0 < s) :
    D s L U = 1 - W s * Q (-200-L) (U-129) (1/s) := by
  unfold D W Q P
  field_simp
  ring

theorem endpoint {A s L U : ℝ} (ha : 5 ≤ A) (hs : A ≤ s)
    (hl : L ≤ -200) (hu : 129 ≤ U) : D A L U ≤ D s L U := by
  have a0 : 0 < A := by linarith
  have s0 := a0.trans_le hs
  have l0 := sub_nonneg.mpr hl
  have u0 := sub_nonneg.mpr hu
  rw [identityD A L U a0, identityD s L U s0]
  apply sub_le_sub_left
  apply mul_le_mul (weight ha hs) _ (by unfold Q; positivity) (by unfold W; positivity)
  unfold Q
  gcongr

def F (a y : ℝ) := y * P a (log y) / (log y)^6
def Y (f : ℝ → ℝ) (x : ℝ) :=
  (log x)^6/x^2 * ((exp 1*x/log x)*f (x/exp 1) - (f x)^2)

lemma normalize (x L U : ℝ) (hx : 0 < x) (ht : 1 < log x) :
    D (log x - 1) L U =
      (log x)^6/x^2 * ((exp 1*x/log x)*F L (x/exp 1) - (F U x)^2) := by
  unfold D F
  rw [log_div hx.ne' (exp_pos 1).ne', log_exp, sub_add_cancel]
  have ht0 : 0 < log x := by linarith
  have hs := sub_pos.mpr ht
  field_simp

theorem transfer {A L U : ℝ} {f : ℝ → ℝ}
    (ha : 5 ≤ A) (hl : L ≤ -200) (hu : 129 ≤ U)
    (hf : ∀ y ≥ exp A, 0 ≤ f y ∧ F L y < f y ∧ f y < F U y)
    {x : ℝ} (hx : exp (A+1) ≤ x) : D A L U < Y f x := by
  have x0 := (exp_pos _).trans_le hx
  have ht := (le_log_iff_exp_le x0).mpr hx
  have ht1 : 1 < log x := by linarith
  have ht0 : 0 < log x := by linarith
  have hx' : exp A ≤ x := (le_log_iff_exp_le x0).mp (by linarith)
  have he : exp A ≤ x/exp 1 := by
    rw [le_div_iff₀ (exp_pos 1), ← exp_add]
    exact hx
  obtain ⟨h0, _, hU⟩ := hf x hx'
  have hL := (hf _ he).2.1
  refine lt_of_le_of_lt (endpoint ha (show A ≤ log x - 1 by linarith) hl hu) ?_
  rw [normalize x L U x0 ht1]
  unfold Y
  apply mul_lt_mul_of_pos_left _ (by positivity)
  exact sub_lt_sub (mul_lt_mul_of_pos_left hL (by positivity))
    (by gcongr)

def Bracket (g : ℝ → ℝ) : Prop :=
  ∀ y ≥ exp 4096, F 112 y < g y ∧ g y < F 129 y

def Budget (g f : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ y ≥ exp 4096, 0 ≤ f y ∧ |f y - g y| ≤ B*y/(log y)^6

def d (B : ℝ) := D 4096 (112-B) (129+B)

theorem robust {g f : ℝ → ℝ} {B x : ℝ}
    (bg : Bracket g) (bf : Budget g f B) (hB : 312 ≤ B)
    (hx : exp 4097 ≤ x) : d B < Y f x := by
  unfold d
  apply transfer (by norm_num) (by linarith) (by linarith) _ (by norm_num; exact hx)
  intro y hy
  obtain ⟨hl, hu⟩ := bg y hy
  obtain ⟨h0, hb⟩ := bf y hy
  obtain ⟨hm, hp⟩ := abs_le.mp hb
  rw [show F (112-B) y = F 112 y - B*y/(log y)^6 by unfold F P; ring,
      show F (129+B) y = F 129 y + B*y/(log y)^6 by unfold F P; ring]
  exact ⟨h0, by linarith, by linarith⟩

theorem benchmark {g f : ℝ → ℝ} {x : ℝ}
    (bg : Bracket g) (bf : Budget g f 950)
    (hx : exp 4097 ≤ x) : 0.301034 < Y f x :=
  lt_trans (by norm_num [d,D,P]) (robust bg bf (by norm_num) hx)

theorem resilient {g f : ℝ → ℝ} {x : ℝ}
    (bg : Bracket g) (bf : Budget g f 1087)
    (hx : exp 4097 ≤ x) : 1/5 < Y f x :=
  lt_trans (by norm_num [d,D,P]) (robust bg bf (by norm_num) hx)

def row (B n : ℝ) : Prop := n < 10^6*d B ∧ 10^6*d B < n+1

theorem tableCheck :
    row 950 301034 ∧ row 1087 200651 ∧ row 1088 199919 ∧
    row 1360 619 ∧ row 1361 (-114) := by
  norm_num [row,d,D,P]

#print axioms tableCheck
#print axioms endpoint
#print axioms transfer
#print axioms robust
#print axioms benchmark
#print axioms resilient
end
end Stable
