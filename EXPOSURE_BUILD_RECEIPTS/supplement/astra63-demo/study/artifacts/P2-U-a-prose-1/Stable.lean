import Mathlib
set_option maxHeartbeats 2000000
noncomputable section
open Real

def P (M z : ℝ) := 1+z+2*z^2+6*z^3+24*z^4+M*z^5

def D (m w : ℝ) :=
 (-206-m)*w+(-311-5*m)*w^2+(-272-10*m)*w^3+
 (-126-10*m)*w^4+(-24-5*m)*w^5+(-m)*w^6

def E (M z : ℝ) :=
 (72+2*M)*z+(132+2*M)*z^2+(288+4*M)*z^3+
 (576+12*M)*z^4+48*M*z^5+M^2*z^6

def G (m M c A : ℝ) :=
 1-D m (1/A)-E M (1/(A+1))-c*(1+1/A)^5-
 2*c*P M (1/(A+1))-c^2*(1/(A+1))^4

theorem endpoint {m M c A s : ℝ} (hm : m ≤ -206) (hM : 0 ≤ M)
    (hc : 0 ≤ c) (hA : 0 < A) (hs : A ≤ s) :
    G m M c A ≤ G m M c s := by
  have sp := hA.trans_le hs
  have hw := one_div_le_one_div_of_le hA hs
  have hz := one_div_le_one_div_of_le (show 0 < A+1 by positivity)
    (show A+1 ≤ s+1 by linarith)
  have hd : D m (1/s) ≤ D m (1/A) := by
    have h1 : 0 ≤ -206-m := by linarith
    have h2 : 0 ≤ -311-5*m := by linarith
    have h3 : 0 ≤ -272-10*m := by linarith
    have h4 : 0 ≤ -126-10*m := by linarith
    have h5 : 0 ≤ -24-5*m := by linarith
    have h6 : 0 ≤ -m := by linarith
    unfold D
    gcongr
  have he : E M (1/(s+1)) ≤ E M (1/(A+1)) := by
    unfold E
    gcongr
  have hp : P M (1/(s+1)) ≤ P M (1/(A+1)) := by
    unfold P
    gcongr
  unfold G
  gcongr

theorem identityGap (m M c s : ℝ) (hs : 0 < s) :
 G m M c s =
 (s+1)^5/s*(P m (1/s)-c/s^4) -
 (s+1)^4*(P M (1/(s+1))+c/(s+1)^4)^2 := by
  unfold G P D E
  field_simp
  ring

theorem stable {m M c A s a b : ℝ} (hm : m ≤ -206) (hM : 0 ≤ M)
    (hc : 0 ≤ c) (hA : 0 < A) (hs : A ≤ s)
    (ha : P m (1/s)-c/s^4 < a)
    (hb : b ≤ P M (1/(s+1))+c/(s+1)^4) (hn : 0 ≤ b) :
    G m M c A < (s+1)^5/s*a-(s+1)^4*b^2 := by
  have sp := hA.trans_le hs
  refine lt_of_le_of_lt (endpoint hm hM hc hA hs) ?_
  rw [identityGap m M c s sp]
  have h := mul_lt_mul_of_pos_left ha (show 0 < (s+1)^5/s by positivity)
  have k : (s+1)^4*b^2 ≤ (s+1)^4*(P M (1/(s+1))+c/(s+1)^4)^2 := by gcongr
  linarith only [h,k]

def RBracket (p : ℝ → ℝ) :=
 ∀ y : ℝ, exp 4096 ≤ y →
 P 112 (1/log y) < log y*p y/y ∧ log y*p y/y < P 129 (1/log y)

def Budget (p f : ℝ → ℝ) (B c : ℝ) :=
 ∀ y : ℝ, exp 4096 ≤ y →
 |f y-p y| ≤ (B+c*log y)*y/(log y)^6

def Y (f : ℝ → ℝ) (x : ℝ) :=
 (log x)^6/x^2*((exp 1*x/log x)*f (x/exp 1)-(f x)^2)

variable {p f : ℝ → ℝ} {B c : ℝ}

theorem envelope (hp : RBracket p) (hf : Budget p f B c)
    (y : ℝ) (hy : exp 4096 ≤ y) :
    P (112-B) (1/log y)-c/(log y)^4 < log y*f y/y ∧
    log y*f y/y ≤ P (129+B) (1/log y)+c/(log y)^4 := by
  have yp := (exp_pos _).trans_le hy
  have r : 4096 ≤ log y := (le_log_iff_exp_le yp).mpr hy
  have rp : 0 < log y := by linarith
  have e : |log y*f y/y-log y*p y/y| ≤ B*(1/log y)^5+c/(log y)^4 := by
    rw [show log y*f y/y-log y*p y/y = log y/y*(f y-p y) by ring,
      abs_mul, abs_of_pos (show 0 < log y/y by positivity)]
    refine (mul_le_mul_of_nonneg_left (hf y hy) (by positivity : 0 ≤ log y/y)).trans ?_
    exact le_of_eq (by field_simp)
  obtain ⟨lo,hi⟩ := hp y hy
  unfold P at *
  constructor <;> linarith only [lo,hi,(abs_le.mp e).1,(abs_le.mp e).2]

theorem transfer (hp : RBracket p) (hf : Budget p f B c)
    (hn : ∀ y, 0 < y → 0 ≤ f y) (hB : 318 ≤ B) (hc : 0 ≤ c)
    {x : ℝ} (hx : exp 4097 ≤ x) :
    G (112-B) (129+B) c 4096 < Y f x := by
  have xp := (exp_pos _).trans_le hx
  have r : 4097 ≤ log x := (le_log_iff_exp_le xp).mpr hx
  have rp : 0 < log x := by linarith
  have yp : 0 < x / exp 1 := by positivity
  have l : log (x/exp 1) = log x-1 := by
    rw [log_div xp.ne' (exp_pos _).ne',log_exp]
  have s : 4096 ≤ log (x/exp 1) := by rw [l]; linarith
  have ha := (envelope hp hf _ ((le_log_iff_exp_le yp).mp s)).1
  have hb := (envelope hp hf x (exp_le_exp.mpr (by norm_num : (4096:ℝ) ≤ 4097) |>.trans hx)).2
  have l' : log (x/exp 1)+1 = log x := by rw [l]; ring
  have bn : 0 ≤ log x*f x/x := by have := hn x xp; positivity
  have aux := stable (m := 112-B) (M := 129+B) (by linarith) (by linarith)
    hc (by norm_num) s ha (by rw [l']; exact hb) bn
  rw [l'] at aux
  have sp : 0 < log (x/exp 1) := by linarith
  refine aux.trans_eq ?_
  unfold Y
  have ep := exp_pos 1
  field_simp

theorem benchmark (hp : RBracket p)
    (hf : ∀ y : ℝ, exp 4096 ≤ y → |f y-p y| ≤ 950*y/(log y)^6)
    (hn : ∀ y, 0 < y → 0 ≤ f y)
    {x : ℝ} (hx : exp 4097 ≤ x) :
    301034/1000000 < Y f x := by
  have h : Budget p f 950 0 := by intro y hy; simpa using hf y hy
  refine lt_trans ?_ (transfer hp h hn (by norm_num) (by norm_num) hx)
  norm_num [G,D,E,P]

#print axioms stable
#print axioms transfer
#print axioms benchmark

def CheckRow (B c k : ℝ) :=
 k/1000000 < G (112-B) (129+B) c 4096 ∧
 G (112-B) (129+B) c 4096 < (k+1)/1000000

theorem comparisons :
    CheckRow 950 0 301034 ∧ CheckRow 1087 0 200651 ∧
    CheckRow 1088 0 199919 ∧ CheckRow 1360 0 619 ∧
    CheckRow 1361 0 (-114) ∧ CheckRow 318 (1/4) 13686 := by
  norm_num [CheckRow,G,D,E,P]

#print axioms comparisons
