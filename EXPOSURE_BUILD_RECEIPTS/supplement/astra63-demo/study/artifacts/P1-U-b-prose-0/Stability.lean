import Mathlib

noncomputable section
namespace Stability
open Real
set_option maxHeartbeats 4000000

def H (t : ℝ) := t^5+t^4+2*t^3+6*t^2+24*t
def E (a b : ℝ) :=
  (a+1)^5 * (H a - 166 - b) / a^6 - (H (a+1)+406+b)^2 / (a+1)^6
def Q (b w : ℝ) :=
  (838+b*3)*w^1 +
  (5628+b*23)*w^2 +
  (18410+b*87)*w^3 +
  (42520+b*221)*w^4 +
  (84920+b*432)*w^5 +
  (256828+b*1342)*w^6 +
  (67660+b*462)*w^7 +
  (50467+b*330)*w^8 +
  (26002+b*165)*w^9 +
  (8860+b*55)*w^10 +
  (1802+b*11)*w^11 +
  (166+b*1)*w^12 + b^2*w^6

theorem identity {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (1+1/a)^6 * E a b = 1 - Q b (1/a) := by
  unfold E H Q
  field_simp
  ring

theorem endpoint {A a b c : ℝ} (hA : 0 < A) (ha : A ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h : c ≤ E A b) : c ≤ E a b := by
  have pa := hA.trans_le ha
  have inv := one_div_le_one_div_of_le hA ha
  have mon : Q b (1/a) ≤ Q b (1/A) := by
    unfold Q
    gcongr
  apply le_of_mul_le_mul_left _ (show 0 < (1+1/a)^6 by positivity)
  calc
    _ ≤ (1+1/A)^6*c := by gcongr
    _ ≤ (1+1/A)^6*E A b := by gcongr
    _ = 1-Q b (1/A) := identity hA b
    _ ≤ 1-Q b (1/a) := by gcongr
    _ = _ := (identity pa b).symm

theorem test : (266:ℝ)/1000 ≤ E 3400 550 := by norm_num [E,H]
#print axioms endpoint
#print axioms test

def S (x : ℝ) := x * H (log x) / (log x)^6
def Y (f : ℝ → ℝ) (x : ℝ) :=
  (log x)^6 / x^2 * (exp 1 * x / log x * f (x / exp 1) - f x ^ 2)

def Bracket (P : ℝ → ℝ) : Prop :=
  ∀ y ≥ exp 3400,
    S y - 166*y/(log y)^6 < P y ∧ P y < S y + 406*y/(log y)^6

def Budget (A b : ℝ) (P f : ℝ → ℝ) : Prop :=
  ∀ y ≥ exp A, |f y - P y| ≤ b*y/(log y)^6

lemma bounds {P f : ℝ → ℝ} {A b y : ℝ} (hp : Bracket P)
    (hA : 3400 ≤ A) (hf : Budget A b P f) (hy : exp A ≤ y) :
    y*(H (log y)-166-b)/(log y)^6 < f y ∧
    f y < y*(H (log y)+406+b)/(log y)^6 := by
  obtain ⟨l,u⟩ := hp y ((exp_le_exp.mpr hA).trans hy)
  obtain ⟨d,g⟩ := abs_le.mp (hf y hy)
  unfold S at l u
  constructor <;> simp only [mul_sub, mul_add, sub_div, add_div, mul_comm y b, mul_comm y 166, mul_comm y 406] <;> linarith

lemma compare {x a b z v : ℝ} (hx : 0 < x) (ha : 0 < a)
    (hv : 0 ≤ v)
    (hl : x/exp 1*(H a-166-b)/a^6 < z)
    (hu : v < x*(H (a+1)+406+b)/(a+1)^6) :
    E a b < (a+1)^6/x^2 * (exp 1*x/(a+1)*z-v^2) := by
  calc
    E a b = (a+1)^6/x^2 * (exp 1*x/(a+1)*(x/exp 1*(H a-166-b)/a^6)
        - (x*(H (a+1)+406+b)/(a+1)^6)^2) := by
          unfold E
          field_simp
    _ < _ := by
      apply mul_lt_mul_of_pos_left _ (by positivity)
      exact sub_lt_sub (mul_lt_mul_of_pos_left hl (by positivity))
        (pow_lt_pow_left₀ hu hv (by decide))

theorem stable {P f : ℝ → ℝ} {A b c : ℝ} (hp : Bracket P)
    (hA : 3400 ≤ A) (hb : 0 ≤ b) (hc : 0 ≤ c) (testA : c ≤ E A b)
    (hn : ∀ y, 0 ≤ f y) (hf : Budget A b P f) :
    ∀ x ≥ exp (A+1), c < Y f x := by
  intro x hx
  have hx0 := (exp_pos _).trans_le hx
  have hy : exp A ≤ x / exp 1 := (le_div_iff₀ (exp_pos _)).mpr
    (by rw [← exp_add]; exact hx)
  let a := log (x / exp 1)
  have ha : A ≤ a := (le_log_iff_exp_le (by positivity)).mpr hy
  have ht : log x = a+1 := by
    unfold a
    rw [log_div hx0.ne' (exp_pos _).ne', log_exp, sub_add_cancel]
  have hl := (bounds hp hA hf hy).1
  have hu := (bounds hp hA hf ((exp_le_exp.mpr (show A ≤ A+1 by linarith)).trans hx)).2
  rw [ht] at hu
  unfold Y
  rw [ht]
  exact (endpoint (by linarith) ha hb hc testA).trans_lt
    (compare hx0 (by linarith : 0 < a) (hn x) hl hu)

theorem benchmark {P f : ℝ → ℝ} (hp : Bracket P)
    (hn : ∀ y, 0 ≤ f y) (hf : Budget 3400 550 P f) :
    ∀ x ≥ exp 3401, (266:ℝ)/1000 < Y f x := by
  convert stable hp le_rfl (by norm_num) (by norm_num) test hn hf using 2
  all_goals norm_num

#print axioms stable
#print axioms benchmark

theorem tests :
    (1:ℝ)/5 ≤ E 3400 624 ∧ E 3400 625 < 1/5 ∧
    (4:ℝ)/10000 ≤ E 3400 851 ∧ E 3400 852 < 0 := by norm_num [E,H]
#print axioms tests

end Stability
