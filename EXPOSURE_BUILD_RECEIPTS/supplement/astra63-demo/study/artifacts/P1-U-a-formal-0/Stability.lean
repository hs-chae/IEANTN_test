import Mathlib
open Real
namespace Stability
noncomputable section
def P (b u : ℝ) := u^5+u^4+2*u^3+6*u^2+24*u+b
def B (b y : ℝ) := y * P b (log y) / (log y)^6
def L (s D : ℝ) := (s+1)^5*P (-166-D) s/s^6 - (P (406+D) (s+1))^2/(s+1)^6
def C (w v h : ℝ) :=
  h*(1+w)^6 + v^2*w^4 +
  (838*w+3*v) + (5628*w+23*v)*w +
  (18410*w+87*v)*w^2 + (42520*w+221*v)*w^3 +
  (84920*w+432*v)*w^4 + (256828*w+1342*v)*w^5 +
  (67660*w+462*v)*w^6 + (50467*w+330*v)*w^7 +
  (26002*w+165*v)*w^8 + (8860*w+55*v)*w^9 +
  (1802*w+11*v)*w^10 + (166*w+v)*w^11

set_option maxHeartbeats 3000000
theorem cert (s D h : ℝ) (hs : 0 < s) :
    (1+1/s)^6*(L s D - h) = 1-C (1/s) (D/s) h := by
  unfold C L P
  have hp : 0 < s+1 := by positivity
  field_simp
  ring

theorem mono {w W v V h : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v)
    (hh : 0 ≤ h) (a : w ≤ W) (b : v ≤ V) : C w v h ≤ C W V h := by
  have hW := hw.trans a
  have hV := hv.trans b
  unfold C
  gcongr

theorem test {T s d r h : ℝ} (ht : 0 < T) (hs : T ≤ s)
    (hd : 0 ≤ d) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (he : h ≤ L T (d+r*T)) : h ≤ L s (d+r*s) := by
  have sp := ht.trans_le hs
  have hw : 1/s ≤ 1/T := by gcongr
  have hv : (d+r*s)/s ≤ (d+r*T)/T := by
    rw [add_div, add_div, mul_div_cancel_right₀ _ sp.ne', mul_div_cancel_right₀ _ ht.ne']
    gcongr
  have hm := mono (by positivity) (by positivity) hh hw hv
  have hm' := sub_le_sub_left hm (1 : ℝ)
  rw [← cert _ _ _ ht, ← cert _ _ _ sp] at hm'
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((mul_nonneg (by positivity) (sub_nonneg.mpr he)).trans hm') (by positivity))

def Y (f : ℝ → ℝ) (x : ℝ) :=
  (log x)^6 / x^2 * (exp 1*x/log x*f (x/exp 1) - f x^2)

def Bracket (p : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ y, exp T ≤ y → B (-166) y < p y ∧ p y < B 406 y

def Budget (f p : ℝ → ℝ) (T d r : ℝ) : Prop :=
  ∀ y, exp T ≤ y → |f y-p y| ≤ (d+r*(log y-1))*y/(log y)^6

lemma pair {p f : ℝ → ℝ} {T d r D y : ℝ}
    (hb : Bracket p T) (he : Budget f p T d r)
    (hy : exp T ≤ y) (hd : d+r*(log y-1) ≤ D) :
    B (-166-D) y < f y ∧ f y < B (406+D) y := by
  have yp := (exp_pos T).trans_le hy
  have hd' : (d+r*(log y-1))*y/(log y)^6 ≤ D*y/(log y)^6 := by gcongr
  obtain ⟨hl,hu⟩ := abs_le.mp ((he y hy).trans hd')
  obtain ⟨hl',hu'⟩ := hb y hy
  rw [show B (-166-D) y = B (-166) y - D*y/(log y)^6 by unfold B P; ring,
      show B (406+D) y = B 406 y + D*y/(log y)^6 by unfold B P; ring]
  constructor <;> linarith only [hl,hu,hl',hu']

lemma reduce {x D : ℝ} {f : ℝ → ℝ} (hx : 0 < x) (hs : 0 < log x - 1)
    (hn : 0 ≤ f x)
    (hl : B (-166-D) (x/exp 1) < f (x/exp 1)) (hu : f x < B (406+D) x) :
    L (log x-1) D < Y f x := by
  have ht : 0 < log x := by linarith
  unfold Y
  calc
    _ = (log x)^6 / x^2 * (exp 1*x/log x*B (-166-D) (x/exp 1) - B (406+D) x ^2) := by
      unfold B L
      rw [log_div hx.ne' (exp_pos _).ne', log_exp, sub_add_cancel]
      field_simp
    _ < _ := mul_lt_mul_of_pos_left (sub_lt_sub
        (mul_lt_mul_of_pos_left hl (by positivity))
        (sq_lt_sq' (by linarith) hu)) (by positivity)

theorem robust {T d r h : ℝ} {p f : ℝ → ℝ}
    (ht : 0 < T) (hd : 0 ≤ d) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (hb : Bracket p T) (he : Budget f p T d r)
    (hn : ∀ y, 0 < y → 0 ≤ f y)
    (endpoint : h ≤ L T (d+r*T))
    (x : ℝ) (hx : exp (T+1) ≤ x) : h < Y f x := by
  have xp := (exp_pos _).trans_le hx
  have hs : T ≤ log x - 1 := by
    have := log_le_log (exp_pos _) hx
    rw [log_exp] at this
    linarith
  have hy : exp T ≤ x/exp 1 := by
    rw [le_div_iff₀ (exp_pos _), ← exp_add]
    exact hx
  have hx' : exp T ≤ x := (exp_le_exp.mpr (by linarith : T ≤ T+1)).trans hx
  have bound : d+r*(log (x/exp 1)-1) ≤ d+r*(log x-1) := by
    rw [log_div xp.ne' (exp_pos _).ne', log_exp]
    gcongr; linarith
  exact (test ht hs hd hr hh endpoint).trans_lt
    (reduce xp (ht.trans_le hs) (hn x xp) (pair hb he hy bound).1
      (pair hb he hx' le_rfl).2)

theorem benchmark {p f : ℝ → ℝ}
    (hb : Bracket p 3400)
    (he : ∀ y, exp 3400 ≤ y → |f y-p y| ≤ 550*y/(log y)^6)
    (hn : ∀ y, 0 < y → 0 ≤ f y)
    (x : ℝ) (hx : exp 3401 ≤ x) : 266182/1000000 < Y f x := by
  apply robust (T := 3400) (d := 550) (r := 0) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hb _ hn
  all_goals first | simpa [Budget] using he | norm_num [L,P] at hx ⊢
  all_goals assumption

theorem growing {p f : ℝ → ℝ}
    (hb : Bracket p 3400) (he : Budget f p 3400 0 (624/3400))
    (hn : ∀ y, 0 < y → 0 ≤ f y)
    (x : ℝ) (hx : exp 3401 ≤ x) : 1/5 < Y f x := by
  apply robust (by norm_num : (0:ℝ) < 3400) (by norm_num : (0:ℝ) ≤ 0)
    (by norm_num : (0:ℝ) ≤ 624/3400) (by norm_num) hb he hn
  · norm_num [L,P]
  · norm_num at hx ⊢
    exact hx

theorem table :
    (266182 < 10^6 * L 3400 550 ∧ 10^6 * L 3400 550 < 266183) ∧
    (200856 < 10^6 * L 3400 624 ∧ 10^6 * L 3400 624 < 200857) ∧
    (199973 < 10^6 * L 3400 625 ∧ 10^6 * L 3400 625 < 199974) ∧
    (463 < 10^6 * L 3400 851 ∧ 10^6 * L 3400 851 < 464) ∧
    (-419 < 10^6 * L 3400 852 ∧ 10^6 * L 3400 852 < -418) := by
  norm_num [L,P]

#print axioms cert
#print axioms robust
#print axioms benchmark
#print axioms growing
#print axioms table
end
end Stability
