import Mathlib
set_option maxHeartbeats 4000000
noncomputable section

def loss (u v z : ℝ) :=
  (160 + 1*u + 2*v)*z^1 +
  (1230 + 11*u + 12*v)*z^2 +
  (4988 + 55*u + 32*v)*z^3 +
  (14494 + 165*u + 56*v)*z^4 +
  (31928 + 330*u + 102*v)*z^5 +
  (50692 + 462*u + 268*v + v^2)*z^6 +
  (37168 + 462*u)*z^7 +
  (28687 + 330*u)*z^8 +
  (15112 + 165*u)*z^9 +
  (5230 + 55*u)*z^10 +
  (1076 + 11*u)*z^11 +
  (100 + 1*u)*z^12

def P (r a : ℝ) := r^5+r^4+2*r^3+6*r^2+24*r+a
def H (r a b : ℝ) :=
  ((r+1)^11*P r a - r^6*P (r+1) b ^ 2)/(r^6*(r+1)^6)

theorem identityH {r : ℝ} (hr : 0 < r) (u v : ℝ) :
    H r (-100-u) (100+v) = (1-loss u v (1/r))/(1+1/r)^6 := by
  unfold H P loss
  field_simp
  ring

theorem endpoint {A r u v h : ℝ} (hA : 0 < A) (hr : A ≤ r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hh : 0 ≤ h)
    (he : h ≤ H A (-100-u) (100+v)) :
    h ≤ H r (-100-u) (100+v) := by
  have rp := hA.trans_le hr
  rw [identityH hA, le_div_iff₀ (by positivity)] at he
  rw [identityH rp, le_div_iff₀ (by positivity)]
  have hz : 1/r ≤ 1/A := one_div_le_one_div_of_le hA hr
  refine le_trans ?_ (le_trans he ?_)
  · gcongr
  · apply sub_le_sub_left
    unfold loss
    gcongr

theorem transfer {r x E F G a b : ℝ} (hr : 0 < r) (hx : 0 < x)
    (he : 0 < E) (hf : 0 ≤ F)
    (lo : (x/E)*P r a/r^6 < G) (hi : F < x*P (r+1) b/(r+1)^6) :
    H r a b < (r+1)^6/x^2 * (E*x/(r+1)*G - F^2) := by
  calc
    _ = (r+1)^6/x^2 * (E*x/(r+1)*((x/E)*P r a/r^6) -
        (x*P (r+1) b/(r+1)^6)^2) := by
          unfold H
          field_simp
    _ < _ := by gcongr

theorem budget950 {r : ℝ} (hr : 4096 ≤ r) :
    30103/100000 ≤ H r (-838) 1079 := by
  convert endpoint (A := 4096) (r := r) (u := 738) (v := 979)
    (h := 30103/100000) (by norm_num) hr (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [H,P]) using 2 <;> norm_num

#print axioms endpoint
#print axioms transfer
#print axioms budget950

open Real

theorem benchmark (g f : ℝ → ℝ)
    (br : ∀ y ≥ exp 4096,
      y*P (log y) 112/(log y)^6 < g y ∧ g y < y*P (log y) 129/(log y)^6)
    (nn : ∀ y > 0, 0 ≤ f y)
    (err : ∀ y ≥ exp 4096, |f y - g y| ≤ 950*y/(log y)^6)
    (x : ℝ) (hx : exp 4097 ≤ x) :
    30103/100000 < (log x)^6/x^2 * (exp 1*x/log x*f (x/exp 1) - f x^2) := by
  have xp := (exp_pos _).trans_le hx
  have tx : 4097 ≤ log x := (le_log_iff_exp_le xp).2 hx
  have x0 : exp 4096 ≤ x := le_trans (exp_le_exp.mpr (by norm_num)) hx
  have yp : 0 < x/exp 1 := by positivity
  have ly : log (x/exp 1) = log x - 1 := by
    rw [log_div xp.ne' (exp_pos _).ne', log_exp]
  have y0 : exp 4096 ≤ x/exp 1 := by
    rw [← le_log_iff_exp_le yp, ly]
    linarith
  have lo : (x/exp 1)*P (log (x/exp 1)) (-838)/log (x/exp 1)^6 < f (x/exp 1) := by
    have h := (br _ y0).1
    have k := (abs_le.mp (err _ y0)).1
    unfold P at h ⊢
    ring_nf at h k ⊢
    linarith
  have hi : f x < x*P (log x) 1079/log x^6 := by
    have h := (br _ x0).2
    have k := (abs_le.mp (err _ x0)).2
    unfold P at h ⊢
    ring_nf at h k ⊢
    linarith
  rw [ly] at lo
  have s : log x - 1 + 1 = log x := by ring
  have b := budget950 (r := log x - 1) (by linarith)
  have h := b.trans_lt (transfer (by linarith) xp (exp_pos 1) (nn x xp) lo
    (by rw [s]; exact hi))
  rw [s] at h
  exact h

#print axioms benchmark
