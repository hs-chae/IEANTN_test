import Mathlib

set_option maxHeartbeats 4000000
noncomputable section
namespace Stability
open Real
def p (z u : ℝ) := 1+u+2*u^2+6*u^3+24*u^4+z*u^5
def D (L U v : ℝ) := (1+v)^4 / v^4 * ((1+v)*p L v - p U (v/(1+v)) ^ 2)

def H (L U v : ℝ) :=
  (2*U-L-140)*v + (12*U-11*L-1070)*v^2 +
  (32*U-55*L-3712)*v^3 + (56*U-165*L-7606)*v^4 +
  (102*U-330*L-11272)*v^5 + (U^2+68*U-462*L-12308)*v^6 +
  (-462*L-9032)*v^7 + (-330*L-4313)*v^8 +
  (-165*L-1388)*v^9 + (-55*L-270)*v^10 + (-11*L-24)*v^11 + (-L)*v^12

lemma expand (L U v : ℝ) (hv : 0 < v) :
    (1+v)^6 * D L U v = 1 - H L U v := by
  unfold D p H
  field_simp
  ring

theorem transfer {L U v w c : ℝ} (hl : L ≤ -100) (hu : 129 ≤ U)
    (hv : 0 < v) (hvw : v ≤ w) (hc : 0 ≤ c) (test : c ≤ D L U w) :
    c ≤ D L U v := by
  have hw := hv.trans_le hvw
  have hm : H L U v ≤ H L U w := by
    unfold H
    gcongr <;> linarith [sq_nonneg U]
  apply le_of_mul_le_mul_left _ (show 0 < (1+v)^6 by positivity)
  calc
    _ ≤ (1+w)^6 * c := by gcongr
    _ ≤ (1+w)^6 * D L U w := by gcongr
    _ = 1 - H L U w := expand _ _ _ hw
    _ ≤ 1 - H L U v := by linarith
    _ = _ := (expand _ _ _ hv).symm

def B (z x : ℝ) := x * p z (1/log x) / log x
def Y (f : ℝ → ℝ) (x : ℝ) :=
  (log x)^6 / x^2 * (exp 1 * x / log x * f (x / exp 1) - f x ^ 2)

lemma substB {x : ℝ} (hx : 0 < x) (ht : 1 < log x) (L U : ℝ) :
    (log x)^6 / x^2 * (exp 1 * x / log x * B L (x / exp 1) - B U x ^ 2)
      = D L U (1/(log x - 1)) := by
  have hp : 0 < log x - 1 := by linarith
  have ht' : 0 < log x := by linarith
  have he := exp_pos 1
  have id1 : 1 + 1/(log x - 1) = log x / (log x - 1) := by field_simp; ring
  have id2 : 1/(log x - 1) / (log x / (log x - 1)) = 1/log x := by field_simp
  unfold B D
  rw [log_div hx.ne' he.ne', log_exp, id1, id2]
  field_simp

theorem endpoint {A L U c : ℝ} {f : ℝ → ℝ} (ha : 0 < A) (hl : L ≤ -100)
    (hu : 129 ≤ U) (hc : 0 ≤ c) (test : c ≤ D L U (1/A))
    (hn : ∀ x, 0 ≤ f x)
    (band : ∀ x, exp A ≤ x → B L x ≤ f x ∧ f x ≤ B U x)
    (x : ℝ) (h : exp (A+1) ≤ x) : c ≤ Y f x := by
  have hx := (exp_pos _).trans_le h
  have he := exp_pos 1
  have ht : A+1 ≤ log x := by simpa using Real.log_le_log (exp_pos _) h
  have h1 : 1 < log x := by linarith
  have h2 : 0 < log x := by linarith
  have hs : exp A ≤ x / exp 1 := by
    rw [le_div_iff₀ he, ← exp_add]
    exact h
  have hb := (band _ hs).1
  have hd := (band x ((exp_le_exp.mpr (by linarith : A ≤ A+1)).trans h)).2
  have hf := hn x
  have hv : A ≤ log x - 1 := by linarith
  apply le_trans (transfer hl hu (one_div_pos.mpr (ha.trans_le hv))
    (one_div_le_one_div_of_le ha hv) hc test)
  rw [← substB hx h1]
  unfold Y
  gcongr

#print axioms endpoint

lemma affine (z x : ℝ) (h : 0 < log x) :
    B z x = B 0 x + z*x/(log x)^6 := by
  unfold B p
  field_simp
  ring

def Granted (P : ℝ → ℝ) : Prop := ∀ x, exp 4096 ≤ x →
    B 0 x + 112*x/(log x)^6 < P x ∧ P x < B 0 x + 129*x/(log x)^6

theorem robust {P f : ℝ → ℝ} {d c : ℝ} (hp : Granted P)
    (hd : 212 ≤ d) (hc : 0 ≤ c) (test : c ≤ D (112-d) (129+d) (1/4096))
    (hn : ∀ x, 0 ≤ f x)
    (herr : ∀ x, exp 4096 ≤ x → |f x - P x| ≤ d*x/(log x)^6)
    (x : ℝ) (hx : exp 4097 ≤ x) : c ≤ Y f x := by
  refine endpoint (by norm_num : (0:ℝ) < 4096) (by linarith) (by linarith)
      hc test hn ?_ x (by norm_num; exact hx)
  intro y hy
  have ht : 4096 ≤ log y := by simpa using Real.log_le_log (exp_pos _) hy
  have ht' : 0 < log y := by linarith
  rw [affine _ _ ht', affine (129+d) _ ht']
  obtain ⟨a,b⟩ := hp y hy
  obtain ⟨h,k⟩ := abs_le.mp (herr y hy)
  simp only [sub_mul, add_mul, sub_div, add_div]
  constructor <;> linarith

theorem benchmark {P f : ℝ → ℝ} (hp : Granted P)
    (hn : ∀ x, 0 ≤ f x)
    (herr : ∀ x, exp 4096 ≤ x → |f x - P x| ≤ 950*x/(log x)^6)
    (x : ℝ) (hx : exp 4097 ≤ x) : 301034/1000000 ≤ Y f x :=
  robust hp (by norm_num) (by norm_num) (by norm_num [D,p]) hn herr x hx

#print axioms benchmark
theorem checks :
    (301034 < 1000000 * D (112-950) (129+950) (1/4096) ∧ 1000000 * D (112-950) (129+950) (1/4096) < 301035) ∧
    (313490 < 1000000 * D (129-950) (112+950) (1/4096) ∧ 1000000 * D (129-950) (112+950) (1/4096) < 313491) ∧
    (200651 < 1000000 * D (112-1087) (129+1087) (1/4096) ∧ 1000000 * D (112-1087) (129+1087) (1/4096) < 200652) ∧
    (213108 < 1000000 * D (129-1087) (112+1087) (1/4096) ∧ 1000000 * D (129-1087) (112+1087) (1/4096) < 213109) ∧
    (199919 < 1000000 * D (112-1088) (129+1088) (1/4096) ∧ 1000000 * D (112-1088) (129+1088) (1/4096) < 199920) ∧
    (212375 < 1000000 * D (129-1088) (112+1088) (1/4096) ∧ 1000000 * D (129-1088) (112+1088) (1/4096) < 212376) ∧
    (187462 < 1000000 * D (112-1105) (129+1105) (1/4096) ∧ 1000000 * D (112-1105) (129+1105) (1/4096) < 187463) ∧
    (199919 < 1000000 * D (129-1105) (112+1105) (1/4096) ∧ 1000000 * D (129-1105) (112+1105) (1/4096) < 199920) ∧
    (619 < 1000000 * D (112-1360) (129+1360) (1/4096) ∧ 1000000 * D (112-1360) (129+1360) (1/4096) < 620) ∧
    (13075 < 1000000 * D (129-1360) (112+1360) (1/4096) ∧ 1000000 * D (129-1360) (112+1360) (1/4096) < 13076) ∧
    (-114 < 1000000 * D (112-1361) (129+1361) (1/4096) ∧ 1000000 * D (112-1361) (129+1361) (1/4096) < -113) ∧
    (12342 < 1000000 * D (129-1361) (112+1361) (1/4096) ∧ 1000000 * D (129-1361) (112+1361) (1/4096) < 12343) ∧
    (-12570 < 1000000 * D (112-1378) (129+1378) (1/4096) ∧ 1000000 * D (112-1378) (129+1378) (1/4096) < -12569) ∧
    (-114 < 1000000 * D (129-1378) (112+1378) (1/4096) ∧ 1000000 * D (129-1378) (112+1378) (1/4096) < -113)  := by norm_num [D,p]
#print axioms checks
end Stability
