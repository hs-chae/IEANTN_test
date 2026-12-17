import Mathlib

set_option maxHeartbeats 4000000

noncomputable section
namespace Stability
open Real

def P (z c : ℝ) := z^5 + z^4 + 2*z^3 + 6*z^2 + 24*z + c

def H (t a b : ℝ) := t^5 * P (t-1) a / (t-1)^6 - P t b ^ 2 / t^6

def L (t B s : ℝ) := H t (112-B-s*(t-1)) (129+B+s*t)

def C (u : ℝ) :=
  402*u+2282*u^2+5740*u^3+10310*u^4+21950*u^5+82801*u^6+
  208*u^7+2287*u^8+1912*u^9+830*u^10+196*u^11+20*u^12

def Q (u : ℝ) := 2+12*u+32*u^2+56*u^3+102*u^4+590*u^5

def R (u p s m : ℝ) :=
  C u + (p*u+s)*(1+u)^11 + ((p+s)*u+s)*Q u + ((p+s)*u+s)^2*u^4 + m*(1+u)^6

theorem increasing {u v p s m : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hp : 0 ≤ p)
    (hs : 0 ≤ s) (hm : 0 ≤ m) : R u p s m ≤ R v p s m := by
  have hv : 0 ≤ v := hu.trans huv
  unfold R C Q
  gcongr

theorem test {t : ℝ} (ht : 1 < t) (B s m : ℝ) :
    m ≤ L t B s ↔ R (1/(t-1)) (B-132) s m ≤ 1 := by
  have h : 0 < t-1 := by linarith
  have ht' : 0 < t := by linarith
  have hh : (1+1/(t-1))^6 * (L t B s - m) =
      1 - R (1/(t-1)) (B-132) s m := by
    unfold L H P R C Q
    generalize hv : t-1 = v
    have hv' : 0 < v := hv ▸ h
    have he : t = v+1 := by linarith
    rw [he]
    field_simp
    ring
  rw [← sub_nonneg (a := (1:ℝ)), ← hh, mul_nonneg_iff_of_pos_left (by positivity)]
  exact sub_nonneg.symm

theorem uniform {t T B s m : ℝ} (hT : 1 < T) (ht : T ≤ t) (hB : 132 ≤ B)
    (hs : 0 ≤ s) (hm : 0 ≤ m) (check : m ≤ L T B s) : m ≤ L t B s := by
  rw [test (hT.trans_le ht)]
  exact (increasing (by have : 0 < t-1 := by linarith
                        positivity)
    (one_div_le_one_div_of_le (by linarith : 0 < T-1) (by linarith : T-1 ≤ t-1))
    (sub_nonneg.mpr hB) hs hm).trans ((test hT B s m).mp check)

theorem numbers :
    (301034/1000000 < L 4097 950 0 ∧ L 4097 950 0 < 301035/1000000) ∧
    (200651/1000000 < L 4097 1087 0 ∧ L 4097 1087 0 < 200652/1000000) ∧
    (199919/1000000 < L 4097 1088 0 ∧ L 4097 1088 0 < 199920/1000000) ∧
    (619/1000000 < L 4097 1360 0 ∧ L 4097 1360 0 < 620/1000000) ∧
    (-114/1000000 < L 4097 1361 0 ∧ L 4097 1361 0 < -113/1000000) := by
  norm_num [L,H,P]

#print axioms uniform
#print axioms numbers

def S (x : ℝ) := x * P (log x) 0 / (log x)^6

def Bracket (g : ℝ → ℝ) (A : ℝ) :=
  ∀ x : ℝ, exp A ≤ x →
    S x + 112*x/(log x)^6 < g x ∧ g x < S x + 129*x/(log x)^6

def Budget (f g : ℝ → ℝ) (A B s : ℝ) :=
  ∀ x : ℝ, exp A ≤ x → |f x - g x| ≤ (B+s*log x)*x/(log x)^6

def Y (f : ℝ → ℝ) (x : ℝ) :=
  (log x)^6/x^2 * ((exp 1*x/log x)*f (x/exp 1) - f x ^ 2)

theorem envelopes {f g : ℝ → ℝ} {A B s x : ℝ} (hg : Bracket g A)
    (hf : Budget f g A B s) (hx : exp A ≤ x) :
    x * P (log x) (112-B-s*log x) / (log x)^6 < f x ∧
    f x < x * P (log x) (129+B+s*log x) / (log x)^6 := by
  obtain ⟨a,b⟩ := hg x hx
  obtain ⟨c,d⟩ := abs_le.mp (hf x hx)
  unfold S P at *
  constructor
  · calc
      _ = x * (log x ^ 5 + log x ^ 4 + 2 * log x ^ 3 + 6 * log x ^ 2 + 24 * log x + 0) /
          log x ^ 6 + 112*x/log x ^ 6 - (B+s*log x)*x/log x ^ 6 := by ring
      _ < _ := by linarith only [a,c]
  · calc
      _ < S x + 129*x/log x ^ 6 + (B+s*log x)*x/log x ^ 6 := by
        unfold S P
        linarith only [b,d]
      _ = _ := by unfold S P; ring

theorem transfer {f g : ℝ → ℝ} {A B s x : ℝ} (hg : Bracket g A)
    (hf : Budget f g A B s) (hx : exp (A+1) ≤ x) (hA : 0 < A)
    (hn : 0 ≤ f x) : L (log x) B s < Y f x := by
  have hx' := (exp_pos _).trans_le hx
  have ht : A+1 ≤ log x := (le_log_iff_exp_le hx').mpr hx
  have ht' : 0 < log x := by linarith
  have hv : 0 < log x - 1 := by linarith
  have h1 : exp A ≤ x := (exp_le_exp.mpr (by linarith : A ≤ A+1)).trans hx
  have h2 : exp A ≤ x/exp 1 := by
    rw [le_div_iff₀ (exp_pos _), ← exp_add]
    exact hx
  have a := (envelopes hg hf h2).1
  rw [log_div hx'.ne' (exp_pos 1).ne', log_exp] at a
  have b := (envelopes hg hf h1).2
  have bb := pow_lt_pow_left₀ b hn (by decide : (2:ℕ) ≠ 0)
  have he := exp_pos 1
  unfold Y
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left
    (sub_lt_sub (mul_lt_mul_of_pos_left a (by positivity : 0 < exp 1*x/log x)) bb)
    (by positivity : 0 < log x ^ 6/x^2))
  unfold L H
  field_simp

theorem robust {f g : ℝ → ℝ} {A B s m x : ℝ} (hg : Bracket g A)
    (hf : Budget f g A B s) (hx : exp (A+1) ≤ x) (hA : 0 < A)
    (hn : 0 ≤ f x) (hB : 132 ≤ B) (hs : 0 ≤ s) (hm : 0 ≤ m)
    (check : m ≤ L (A+1) B s) : m < Y f x := by
  have ht := (le_log_iff_exp_le ((exp_pos _).trans_le hx)).mpr hx
  exact (uniform (by linarith) ht hB hs hm check).trans_lt (transfer hg hf hx hA hn)

theorem benchmark {f g : ℝ → ℝ} (hg : Bracket g 4096)
    (hf : ∀ y : ℝ, exp 4096 ≤ y → |f y - g y| ≤ 950*y/(log y)^6)
    (hn : ∀ y, 0 ≤ f y) {x : ℝ} (hx : exp 4097 ≤ x) :
    301034/1000000 < Y f x := by
  have hb : Budget f g 4096 950 0 := by simpa [Budget] using hf
  apply robust hg hb (by norm_num; exact hx) (by norm_num) (hn x)
    (by norm_num) le_rfl (by norm_num)
  rw [show (4096:ℝ)+1 = 4097 by norm_num]
  exact numbers.1.1.le

#print axioms robust
#print axioms benchmark
end Stability
