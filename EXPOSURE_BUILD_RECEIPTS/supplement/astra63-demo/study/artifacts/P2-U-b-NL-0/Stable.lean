import Mathlib
set_option maxHeartbeats 4000000
noncomputable section
open Real
namespace Robust
def S (x : ℝ) : ℝ :=
  x * (1/log x + 1/(log x)^2 + 2/(log x)^3 + 6/(log x)^4 + 24/(log x)^5)
def Y (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (log x)^6 / x^2 * ((exp 1*x / log x)*f (x/exp 1) - f x ^2)
def G (z a b : ℝ) : ℝ :=
  (1-z)^5 + z*(1-z)^4 + 2*z^2*(1-z)^3 + 6*z^3*(1-z)^2 +
  24*z^4*(1-z) + b*z^4 -
  (1-z)^6*(1+z+2*z^2+6*z^3+24*z^4+a*z^4)^2
def H (z a : ℝ) : ℝ :=
  -22*a-492 + z*(a^2+26*a+257 + z*(-6*a^2-170*a-1064 +
  z*(15*a^2+530*a+4492 + z*(-20*a^2-802*a-7920 +
  z*(15*a^2+652*a+7044 + z*(-6*a^2-276*a-3168 + z*(a^2+48*a+576)))))))
theorem poly (z a b : ℝ) :
    G z a b = z^4*(1+b-2*a+(128+10*a)*z - (404+22*a+z*H z a)*z^2) := by
  unfold G H
  ring
lemma step {z c r : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/4097)
    (hc : c ≤ 9000) (hr : r ≤ 10000) : c + z*r ≤ 10000 := by
  linarith [mul_le_mul_of_nonneg_left hr hz]
theorem control {z a : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/4097)
    (h : 0 ≤ a) (k : a ≤ 1) : 404+22*a+z*H z a ≤ 500 := by
  have h1 := sq_nonneg a
  have h2 : a^2 ≤ 1 := by nlinarith
  have hb : H z a ≤ 10000 := by
    unfold H
    repeat' first | apply step hz hu | linarith
  linarith [mul_le_mul_of_nonneg_left hb hz]
def U (x c : ℝ) : ℝ := S x + c * (x / (log x)^6)
theorem shift {x : ℝ} (hx : 0 < x) :
    log (x/exp 1) = log x - 1 := by
  rw [log_div hx.ne' (exp_pos _).ne', log_exp]
theorem link {x : ℝ} (hx : 0 < x) (ht : 4097 ≤ log x) (u l : ℝ) :
    (1/log x)^4 * (1-1/log x)^6 *
    ((log x)^6 / x^2 * (exp 1*x/log x * U (x/exp 1) l - U x u ^2)) =
    G (1/log x) (u*(1/log x)) (l*(1/log x)) := by
  unfold U S G
  rw [shift hx]
  have hp : 0 < log x := by linarith
  have hq : 0 < log x - 1 := by linarith
  have he := exp_pos 1
  field_simp

def bracket (p : ℝ → ℝ) : Prop :=
  ∀ x, exp 4096 ≤ x → U x 112 < p x ∧ p x < U x 129
def near (f p : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ x, exp 4096 ≤ x → |f x - p x| ≤ B * (x / (log x)^6)

lemma enclose {x B : ℝ} {f p : ℝ → ℝ} (hp : bracket p)
    (hf : near f p B) (hx : exp 4096 ≤ x) :
    U x (112-B) < f x ∧ f x < U x (129+B) := by
  obtain ⟨l,u⟩ := hp x hx
  obtain ⟨a,b⟩ := abs_le.mp (hf x hx)
  unfold U at *
  constructor <;> linarith

theorem stable {p f : ℝ → ℝ} {B T x : ℝ}
    (hp : bracket p) (hf : near f p B) (hn : ∀ y, 0 < y → 0 ≤ f y)
    (hb : 0 ≤ B) (hT : 4097 ≤ T) (hB : 18+3*B ≤ T)
    (hX : exp T ≤ x) : 1 - (18 + 3*B)/T < Y f x := by
  have hx := lt_of_lt_of_le (exp_pos T) hX
  have ht : T ≤ log x := (le_log_iff_exp_le hx).mpr hX
  have htx := hT.trans ht
  have hpos : 0 < log x := by linarith
  have hT0 : 0 < T := by linarith
  have hx' : exp 4096 ≤ x := (le_log_iff_exp_le hx).mp (by linarith)
  have he := exp_pos 1
  have hy : exp 4096 ≤ x / exp 1 := by
    apply (le_log_iff_exp_le (div_pos hx he)).mp
    rw [shift hx]; linarith
  have up := (enclose hp hf hx').2
  have lo := (enclose hp hf hy).1
  let z := 1/log x
  have hz : 0 < z := by unfold z; positivity
  have hzT : z ≤ 1/T := one_div_le_one_div_of_le hT0 ht
  have hu : z ≤ 1/4097 := hzT.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have h1 : 0 < 1-z := by linarith
  have cmp : G z ((129+B)*z) ((112-B)*z) < z^4 * (1-z)^6 * Y f x := by
    unfold z Y
    rw [← link hx htx]
    apply mul_lt_mul_of_pos_left _ (by change 0 < z^4*(1-z)^6; positivity)
    apply mul_lt_mul_of_pos_left _ (by positivity)
    exact sub_lt_sub (mul_lt_mul_of_pos_left lo (by positivity))
      (pow_lt_pow_left₀ up (hn x hx) (by decide))
  have ha : (129+B)*z ≤ 1 := by
    unfold z
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hpos]
    linarith
  have hc := control hz.le hu (by positivity : 0 ≤ (129+B)*z) ha
  rw [poly, mul_assoc (z^4) ((1-z)^6)] at cmp
  have cc := lt_of_mul_lt_mul_left cmp (by positivity)
  have bound : 1-(18+3*B)/T < (1-z)^6 * Y f x := by
    apply lt_of_le_of_lt _ cc
    have hmul := mul_le_mul_of_nonneg_left hzT (by positivity : 0 ≤ 18+3*B)
    rw [← mul_div_assoc (18+3*B) 1 T, mul_one] at hmul
    linarith only [hmul, mul_le_mul_of_nonneg_right hc (sq_nonneg z),
      sq_nonneg z, mul_nonneg hb (sq_nonneg z)]
  have hp0 : 0 ≤ 1-(18+3*B)/T := sub_nonneg.mpr ((div_le_iff₀ hT0).mpr (by linarith))
  have hq : (1-z)^6 ≤ 1 := pow_le_one₀ h1.le (by linarith)
  by_contra! bad
  exact bound.not_ge ((mul_le_mul_of_nonneg_left bad (by positivity : 0 ≤ (1-z)^6)).trans
    (mul_le_of_le_one_left hp0 hq))

theorem benchmark {p f : ℝ → ℝ} (hp : bracket p) (hf : near f p 950)
    (hn : ∀ y, 0 < y → 0 ≤ f y) {x : ℝ} (hX : exp 4097 ≤ x) :
    1/5 < (1229:ℝ)/4097 ∧ (1229:ℝ)/4097 < Y f x := by
  have h := stable hp hf hn (by norm_num) (by norm_num) (by norm_num) hX
  constructor
  · norm_num
  · linarith
#print axioms Robust.stable
#print axioms Robust.benchmark
end Robust
