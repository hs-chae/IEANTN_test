import StableBounds

open Real IEANTN DudekPlatt.v3
namespace Stable

def Input (A m M : ℝ) : Prop :=
  ∀ y ≥ exp A, mainTerm y + m * y / log y ^ 6 < primeCounting y ∧
    primeCounting y < mainTerm y + M * y / log y ^ 6

def Budget (A d : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x > 0, 0 ≤ f x) ∧ ∀ y ≥ exp A, |f y - primeCounting y| ≤ d * y / log y ^ 6

noncomputable def Y (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  log x ^ 6 / x ^ 2 * (exp 1 * x / log x * f (x / exp 1) - (f x) ^ 2)

def Safe (A m M d c : ℝ) : Prop :=
  εUpper (M + d) (exp (A+1)) - (206 + (1 + 1/A)^6 * (m-d)) ≤ (1-c)*(A+1)

theorem stability {A m M d c : ℝ} (ha : 0 < A) (hm : m ≤ d)
    (hM : 0 ≤ M + d) (hc : c ≤ 1) (safe : Safe A m M d c)
    (inp : Input A m M) {f : ℝ → ℝ} (hf : Budget A d f) {x : ℝ}
    (hx : exp (A+1) ≤ x) : c < Y f x := by
  have hp : 0 < x := (exp_pos _).trans_le hx
  have ht : A+1 ≤ log x := by simpa using log_le_log (exp_pos _) hx
  have ht' : 0 < log x := by linarith
  have b : 1 < exp A := one_lt_exp_iff.mpr ha
  have hlo := lower f (m-d) (exp A) (sub_nonpos.mpr hm) b (by
    intro y hy
    have q := (inp y hy).1
    unfold mainTerm at q
    rw [sub_mul, sub_div]
    linarith only [q, (abs_le.mp (hf.2 y hy)).1]) x (by rwa [mul_comm, ← exp_add])
  have hup := upper f hf.1 (M+d) (exp A) (exp_pos _) (by
    intro y hy
    have q := (inp y hy).2
    unfold mainTerm at q
    rw [add_mul, add_div]
    linarith only [q, (abs_le.mp (hf.2 y hy)).2]) x
    (le_trans (exp_le_exp.mpr (by linarith : A ≤ A+1)) hx)
  have h₁ : εUpper (M+d) x ≤ εUpper (M+d) (exp (A+1)) := by
    unfold εUpper
    rw [log_exp]
    gcongr
  have h₂ : 206 + (1 + 1/A)^6 * (m-d) ≤ εNeg (m-d) (exp A) x := by
    unfold εNeg
    rw [log_exp]
    iterate 6 apply le_add_of_le_of_nonneg _ (by positivity)
    exact le_rfl
  have hh : εUpper (M+d) x - εNeg (m-d) (exp A) x ≤ (1-c)*log x := by
    exact (sub_le_sub h₁ h₂).trans ((show _ ≤ _ from safe).trans
      (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hc)))
  have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh
    (show 0 ≤ log x ^ 7 by positivity)) (sq_nonneg x)
  have alg : (1-c)*log x / log x ^ 7 = (1-c) / log x ^ 6 := by field_simp
  rw [alg, sub_div] at h
  unfold Y
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity : 0 < x^2), mul_comm (log x ^ 6)]
  apply (div_lt_iff₀ (by positivity : 0 < log x ^ 6)).mp
  rw [show c * x^2 / log x^6 = x^2 * (1/log x^6 - (1-c)/log x^6) by ring]
  simp only [div_eq_mul_inv] at h hlo hup ⊢
  linarith only [hup,hlo,h]

theorem first (h : Input 3400 (-166) 406) {f : ℝ → ℝ} (b : Budget 3400 550 f)
    {x : ℝ} (hx : exp 3401 ≤ x) : 26613 / 100000 < Y f x := by
  exact stability (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Safe, εUpper]) h b (by norm_num; exact hx)

theorem second (h : Input 4096 112 129) {f : ℝ → ℝ} (b : Budget 4096 950 f)
    {x : ℝ} (hx : exp 4097 ≤ x) : 301 / 1000 < Y f x := by
  exact stability (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Safe, εUpper]) h b (by norm_num; exact hx)
#print axioms Stable.first
#print axioms Stable.second
end Stable
