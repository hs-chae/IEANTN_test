import Mathlib
open Real
namespace Stability
noncomputable section
set_option maxHeartbeats 3000000

def B (c r : ℝ) := 1+r+2*r^2+6*r^3+24*r^4+c*r^5
def M (c x : ℝ) := x / log x * B c (1 / log x)
def Y (f : ℝ → ℝ) (x : ℝ) :=
  log x ^ 6 / x^2 * (exp 1 * x / log x * f (x / exp 1) - f x ^ 2)
def T (u r : ℝ) := 72+2*u+(132+2*u)*r+(288+4*u)*r^2+
    (576+12*u)*r^3+48*u*r^4+u^2*r^5
def P (z : ℝ) := 65*z^2+114*z^3+152*z^4+182*z^5+206*z^6
def loss (l u r z : ℝ) := r*(T u r+(-206-l)*z^6+r*P z)
def H (l u t : ℝ) := 1-loss l u (1/t) (t/(t-1))

theorem identity (l u x t e : ℝ) (hx : 0 < x) (ht : 1 < t) (he : 0 < e) :
    t^6 / x^2 * (e*x/t * (x/e/(t-1)*B l (1/(t-1))) -
      (x/t*B u (1/t))^2) = H l u t := by
  have hp : 0 < t := by linarith
  have hq : 0 < t-1 := by linarith
  unfold H loss T P B
  field_simp
  ring

theorem mono (l u s t : ℝ) (hl : l ≤ -206) (hu : 0 ≤ u)
    (hs : 1 < s) (hst : s ≤ t) : H l u s ≤ H l u t := by
  have a : 0 < s-1 := by linarith
  have b : 0 < t-1 := by linarith
  have c : 0 < s := by linarith
  have d : 0 < t := by linarith
  have hz : t/(t-1) ≤ s/(s-1) := by
    rw [div_le_div_iff₀ b a]
    linarith
  have hr : 1/t ≤ 1/s := one_div_le_one_div_of_le c hst
  have h : 0 ≤ -206-l := sub_nonneg.mpr hl
  unfold H loss T P
  gcongr

theorem eval (l u x : ℝ) (hx : 0 < x) (ht : 1 < log x) :
    log x ^ 6 / x^2 * (exp 1*x/log x * M l (x/exp 1) -
      M u x ^ 2) = H l u (log x) := by
  unfold M
  rw [log_div hx.ne' (exp_pos 1).ne', log_exp]
  exact identity l u x (log x) (exp 1) hx ht (exp_pos 1)

theorem transfer (A l u : ℝ) (f : ℝ → ℝ) (ha : 0 < A)
    (hl : l ≤ -206) (hu : 0 ≤ u)
    (hf : ∀ y, exp A ≤ y → 0 ≤ f y ∧ M l y < f y ∧ f y ≤ M u y)
    (x : ℝ) (hx : exp (A+1) ≤ x) :
    H l u (A+1) < Y f x := by
  have xp := lt_of_lt_of_le (exp_pos _) hx
  have ht := (le_log_iff_exp_le xp).mpr hx
  have at1 : 1 < A+1 := by linarith
  have tp : 0 < log x := by linarith
  have xm : exp A ≤ x / exp 1 := by
    rw [le_div_iff₀ (exp_pos _), ← exp_add]
    exact hx
  have xx : exp A ≤ x := (exp_le_exp.mpr (by linarith : A ≤ A+1)).trans hx
  obtain ⟨fx, -, fu⟩ := hf x xx
  have fm := (hf _ xm).2.1
  refine lt_of_le_of_lt (mono l u _ _ hl hu at1 ht) ?_
  rw [← eval l u x xp (by linarith)]
  unfold Y
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have hs := pow_le_pow_left₀ fx fu 2
  have hs2 := mul_lt_mul_of_pos_left fm (show 0 < exp 1*x/log x by positivity)
  linarith only [hs, hs2]

def Bracket (p : ℝ → ℝ) := ∀ y, exp 4096 ≤ y → M 112 y < p y ∧ p y < M 129 y
def Allowed (p f : ℝ → ℝ) (d : ℝ) := (∀ y, 0 < y → 0 ≤ f y) ∧
    ∀ y, exp 4096 ≤ y → |f y - p y| ≤ d*y/log y^6

theorem shift (a d y : ℝ) : M (a+d) y = M a y + d*y/log y^6 := by
  unfold M B
  simp only [div_eq_mul_inv]
  ring

theorem robust (p f : ℝ → ℝ) (hp : Bracket p) (D d : ℝ)
    (hd : d ≤ D) (hD : 318 ≤ D) (hf : Allowed p f d)
    (x : ℝ) (hx : exp 4097 ≤ x) : H (112-D) (129+D) 4097 < Y f x := by
  have e : (4097 : ℝ) = 4096+1 := by norm_num
  rw [e] at hx ⊢
  refine transfer 4096 _ _ f (by norm_num) (by linarith) (by linarith) ?_ x hx
  intro y hy
  have yp := lt_of_lt_of_le (exp_pos _) hy
  have he : d*y/log y^6 ≤ D*y/log y^6 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd yp.le) (by positivity)
  obtain ⟨h1,h2⟩ := abs_le.mp ((hf.2 y hy).trans he)
  obtain ⟨h3,h4⟩ := hp y hy
  refine ⟨hf.1 y yp, ?_, ?_⟩
  · rw [sub_eq_add_neg, shift, neg_mul, neg_div]
    linarith
  · rw [shift]
    linarith

def primes (y : ℝ) : ℝ := ((Finset.range (⌊y⌋₊+1)).filter Nat.Prime).card

theorem benchmark (hp : Bracket primes) (f : ℝ → ℝ) (hf : Allowed primes f 950)
    (x : ℝ) (hx : exp 4097 ≤ x) : 3010345/10000000 < Y f x := by
  refine lt_trans ?_ (robust primes f hp 950 950 le_rfl (by norm_num) hf x hx)
  norm_num [H, loss, T, P]

theorem extra (hp : Bracket primes) (f : ℝ → ℝ) (d : ℝ) (hd : d ≤ 1087)
    (hf : Allowed primes f d) (x : ℝ) (hx : exp 4097 ≤ x) : 1/5 < Y f x := by
  refine lt_trans ?_ (robust primes f hp 1087 d hd (by norm_num) hf x hx)
  norm_num [H, loss, T, P]

#print axioms benchmark
#print axioms extra

theorem positive (hp : Bracket primes) (f : ℝ → ℝ) (d : ℝ) (hd : d ≤ 1360)
    (hf : Allowed primes f d) (x : ℝ) (hx : exp 4097 ≤ x) : 0 < Y f x := by
  refine lt_trans ?_ (robust primes f hp 1360 d hd (by norm_num) hf x hx)
  norm_num [H, loss, T, P]

theorem obstruction (hp : Bracket primes) (d : ℝ) (hd : 0 ≤ d) (hb : d ≤ 1378) :
    ∃ f, Allowed primes f d ∧ Y f (exp 4097) < H (129-d) (112+d) 4097 := by
  let x := exp 4097
  let y := exp 4096
  let E := fun w : ℝ => d*w/log w^6
  let f := fun w => if w = x then primes w + E w else
    if w = y then primes w - E w else primes w
  have lt : y < x := exp_lt_exp.mpr (by norm_num)
  have xp : 0 < x := exp_pos _
  have yp : 0 < y := exp_pos _
  have lx : log x = 4097 := log_exp _
  have ly : log y = 4096 := log_exp _
  have en (w : ℝ) (hw : 0 < w) : 0 ≤ E w := by unfold E; positivity
  have pn (w : ℝ) : 0 ≤ primes w := by unfold primes; positivity
  have lo : E y < primes y := by
    apply lt_trans _ (hp y le_rfl).1
    unfold E M B
    rw [ly]
    linarith only [yp, mul_le_mul_of_nonneg_right hb yp.le]
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro w hw
    unfold f
    split
    · exact add_nonneg (pn _) (en _ hw)
    split
    · subst w; exact sub_nonneg.mpr lo.le
    exact pn _
  · intro w hw
    have he := en w ((exp_pos _).trans_le hw)
    change |f w - primes w| ≤ E w
    rw [abs_le]
    unfold f
    split
    · constructor <;> linarith
    split <;> constructor <;> linarith
  · have fl : f y < M (129-d) y := by
      simp [f, lt.ne, E, sub_eq_add_neg, shift]
      rw [neg_div]
      linarith [(hp y le_rfl).2]
    have fu : M (112+d) x < f x := by
      simp only [f, ite_true, E, shift]
      linarith [(hp x lt.le).1]
    have mu : 0 ≤ M (112+d) x := by
      unfold M B
      rw [lx]
      positivity
    have ex : x/exp 1 = y := by
      unfold x y
      rw [← exp_sub]
      norm_num
    have ev := eval (129-d) (112+d) x xp (by rw [lx]; norm_num)
    rw [lx, ex] at ev
    change Y f x < _
    unfold Y
    rw [lx, ex, ← ev]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    have sq := pow_le_pow_left₀ mu fu.le 2
    have lin := mul_lt_mul_of_pos_left fl (show 0 < exp 1*x/4097 by positivity)
    linarith only [sq, lin]

theorem failure (hp : Bracket primes) :
    ∃ f, Allowed primes f 1378 ∧ Y f (exp 4097) < 0 := by
  obtain ⟨f,h,k⟩ := obstruction hp 1378 (by norm_num) le_rfl
  exact ⟨f,h,lt_trans k (by norm_num [H, loss, T, P])⟩

theorem miss (hp : Bracket primes) :
    ∃ f, Allowed primes f 1105 ∧ Y f (exp 4097) < 1/5 := by
  obtain ⟨f,h,k⟩ := obstruction hp 1105 (by norm_num) (by norm_num)
  exact ⟨f,h,lt_trans k (by norm_num [H, loss, T, P])⟩

#print axioms transfer
#print axioms robust
#print axioms positive
#print axioms failure
#print axioms miss
end
end Stability
