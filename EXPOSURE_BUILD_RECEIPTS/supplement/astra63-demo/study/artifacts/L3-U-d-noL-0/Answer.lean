import Mathlib

namespace LcmStability
open ArithmeticFunction
noncomputable def D (x : ℕ) : ℝ := sigma 1 x

lemma dm {a b : ℕ} (c : a.Coprime b) : D (a*b) = D a * D b := by
  unfold D
  rw [isMultiplicative_sigma.map_mul_of_coprime c, Nat.cast_mul]

/-- Scaling the divisor set gives a lower bound without coprimality. -/
lemma ds {x t : ℕ} (ht : 0 < t) : (t : ℝ) * D x ≤ D (t*x) := by
  unfold D
  suffices t * sigma 1 x ≤ sigma 1 (t*x) by exact_mod_cast this
  simp only [sigma_apply, pow_one, Finset.mul_sum]
  have sub : x.divisors.image (t * ·) ⊆ (t*x).divisors := by
    intro y hy
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hd,hx⟩ := Nat.mem_divisors.mp hd
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_left t hd, mul_ne_zero ht.ne' hx⟩
  have z := Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) sub
  rw [Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ht h)] at z
  exact z

lemma dp {x : ℕ} (hx : 0 < x) : 0 < D x := by
  unfold D
  apply Nat.cast_pos.mpr
  rw [sigma_apply]
  exact Finset.sum_pos (fun i hi => pow_pos (Nat.pos_of_dvd_of_pos
    (Nat.dvd_of_mem_divisors hi) hx) _) ⟨x,Nat.mem_divisors.mpr ⟨dvd_refl _,hx.ne'⟩⟩

lemma d2 (k : ℕ) : D (2^k) = 2^(k+1) - 1 := by
  unfold D
  rw [sigma_apply_prime_pow Nat.prime_two]
  simpa [show (2:ℝ)-1 = 1 by norm_num] using geom_sum_mul (2 : ℝ) (k+1)

/-- Isolate the exact power of two in a to bound the gain from multiplying by four. -/
lemma four {a n : ℕ} (ha : 0 < a) (hn : 0 < n) (hb : 2^a.factorization 2 ≤ n) :
    4 * (1 + 3 / (8 * (n : ℝ))) * D a ≤ D (4*a) := by
  let k := a.factorization 2
  have dv : 2^k ∣ a := by
    apply (Nat.factorization_le_iff_dvd (by positivity) ha.ne').mp
    rw [Nat.factorization_pow, Nat.prime_two.factorization]
    intro i
    by_cases hi : 2 = i
    · subst i; simp [k]
    · simp [hi]
  obtain ⟨b,hb'⟩ := dv
  have bp : b ≠ 0 := by intro h; rw [h,mul_zero] at hb'; omega
  have c : Nat.Coprime 2 b := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    rw [Nat.prime_two.dvd_iff_one_le_factorization bp]
    have e : k = a.factorization 2 := rfl
    have eq := congrArg (fun x : ℕ => x.factorization 2) hb'
    simp only [Nat.factorization_mul (by positivity : (2:ℕ)^k ≠ 0) bp,
      Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,
      Nat.prime_two.factorization_self,smul_eq_mul,mul_one] at eq
    omega
  rw [hb', ← mul_assoc (4:ℕ), show 4 * 2^k = (2:ℕ)^(k+2) by ring,
    dm (c.pow_left _), dm (c.pow_left _), d2, d2, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (dp (Nat.pos_of_ne_zero bp)).le
  have w : (2:ℝ)^k ≤ n := by exact_mod_cast hb
  simp only [pow_add, pow_one]
  field_simp
  nlinarith

abbrev T := Fin 3 → ℕ
def R (p : T) := ∏ i, p i

lemma rp {p : T} (hp : ∀ i, Nat.Prime (p i)) : 0 < R p :=
  Finset.prod_pos fun i _ => (hp i).pos

lemma rd (p : T) (i) : p i ∣ R p := Finset.dvd_prod_of_mem p (Finset.mem_univ i)

lemma rc {p : T} (hp : ∀ i, Nat.Prime (p i)) (mp : StrictMono p)
    {i j} (h : i ≠ j) : (p i).Coprime (p j) :=
  (Nat.coprime_primes (hp i) (hp j)).mpr (mp.injective.ne h)

lemma divR {p : T} (hp : ∀ i, Nat.Prime (p i)) (mp : StrictMono p)
    {x : ℕ} (h : ∀ i, p i ∣ x) : R p ∣ x := by
  rw [R, Fin.prod_univ_three]
  exact ((rc hp mp (by decide : (0:Fin 3) ≠ 2)).mul_left
    (rc hp mp (by decide : (1:Fin 3) ≠ 2))).mul_dvd_of_dvd_of_dvd
      ((rc hp mp (by decide)).mul_dvd_of_dvd_of_dvd (h 0) (h 1)) (h 2)

/-- Evaluate the divisor sum on a squarefree product. -/
lemma dq {p : T} (hp : ∀ i, Nat.Prime (p i)) (mp : StrictMono p) :
    D (R p) = R p * (∏ i, (1 + (1 : ℝ) / p i)) := by
  unfold D R
  rw [isMultiplicative_sigma.map_prod p _ (fun _ _ _ _ h => rc hp mp h)]
  simp only [Nat.cast_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have e := sigma_apply_prime_pow (k := 1) (i := 1) (hp i)
  norm_num [Finset.sum_range_succ] at e
  rw [e]
  push_cast
  have := (hp i).pos
  field_simp
  ring

/-- Relative gain from squaring the prime product. -/
lemma dpp {p : T} (hp : ∀ i, Nat.Prime (p i)) (mp : StrictMono p) :
    D (R p ^ 2) = R p * D (R p) *
      (∏ i, (1 + (1 : ℝ) / (p i * (p i + 1)))) := by
  unfold D R
  rw [← Finset.prod_pow, isMultiplicative_sigma.map_prod (fun i => p i ^ 2) _
    (fun _ _ _ _ h => ((rc hp mp h).pow_left 2).pow_right 2),
    isMultiplicative_sigma.map_prod p _ (fun _ _ _ _ h => rc hp mp h)]
  simp only [Nat.cast_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have e := sigma_apply_prime_pow (k := 1) (i := 1) (hp i)
  norm_num [Finset.sum_range_succ] at e
  rw [sigma_apply_prime_pow (hp i),e]
  norm_num [Finset.sum_range_succ]
  have := (hp i).pos
  field_simp
  ring

/-- Valuations equal to one ensure no prime in the product remains in the cofactor. -/
lemma splitC {p : T} (hp : ∀ i, Nat.Prime (p i)) {x y : ℕ} (hx : 0 < x)
    (v : ∀ i, x.factorization (p i) = 1) (e : x = R p * y) : (R p).Coprime y := by
  have hy : y ≠ 0 := by intro h; rw [h,mul_zero] at e; omega
  apply Nat.Coprime.prod_left
  intro i _
  apply (hp i).coprime_iff_not_dvd.mpr
  rw [(hp i).dvd_iff_one_le_factorization hy]
  have u := v i
  rw [e,Nat.factorization_mul (rp hp).ne' hy,Finsupp.add_apply] at u
  have := ((hp i).dvd_iff_one_le_factorization (rp hp).ne').mp (rd p i)
  omega

/-- Real comparison: A, B, C, I stand for D a, D P, D (P^2), D (4*a).
The strict step uses the upper bound on Q from Euclidean division. -/
lemma combine {P Q A B C E F G H I t : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hp : 0 < P) (hq : 0 < Q)
    (he : 0 < E) (hf : 0 < F) (ht : 0 < t)
    (h : G * H ≤ E * F * (1 - 4 * P / Q))
    (hu : Q < t * (4 * P) + 4 * P)
    (hi : 4 * F * A ≤ I) (hc : C = P * B * E) :
    G * (A * B * (Q * H)) < t * (I * C) := by
  have w : Q * (1 - 4 * P / Q) < t * (4 * P) := by
    field_simp
    linarith
  calc
    _ = A * B * Q * (G * H) := by ring
    _ ≤ A * B * Q * (E * F * (1 - 4 * P / Q)) := by gcongr
    _ = A * B * E * F * (Q * (1 - 4 * P / Q)) := by ring
    _ < A * B * E * F * (t * (4 * P)) := by gcongr
    _ = t * ((4 * F * A) * C) := by rw [hc]; ring
    _ ≤ _ := by rw [hc]; gcongr

lemma valOne {n r : ℕ} (hr : Nat.Prime r) (l : Real.sqrt n < r) (u : r < n) :
    (Nat.lcmUpto n).factorization r = 1 := by
  rw [Nat.factorization_lcmUpto n hr]
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · simpa using u.le
  · exact_mod_cast (Real.sqrt_lt (by positivity) (by positivity)).mp l

lemma keep {a b c s : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (sb : ¬s ∣ b) (sc : ¬s ∣ c) :
    (a*b).factorization s = (a*c).factorization s := by
  simp [Nat.factorization_mul ha.ne' hb.ne', Nat.factorization_mul ha.ne' hc.ne',
    Nat.factorization_eq_zero_of_not_dvd sb,Nat.factorization_eq_zero_of_not_dvd sc]

end LcmStability
open LcmStability

open ArithmeticFunction
open scoped BigOperators
set_option maxHeartbeats 1200000 in
theorem deliver (n : ℕ) (hn : 1 ≤ n) (p q : Fin 3 → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) (hq : ∀ i, Nat.Prime (q i))
    (mp : StrictMono p) (mq : StrictMono q)
    (h1 : Real.sqrt (n : ℝ) < p 0) (h2 : p 2 < q 0) (h3 : q 2 < n)
    (g : ℝ) (hg : 0 < g)
    (h : (1 + g / n) * (∏ i, (1 + (1 : ℝ) / q i)) ≤
      (∏ i, (1 + (1 : ℝ) / (p i * (p i + 1)))) * (1 + (3 : ℝ) / (8 * n)) *
        (1 - 4 * (∏ i, (p i : ℝ)) / ∏ i, (q i : ℝ)))
    (S : Finset ℕ)
    (fixed : ∀ s ∈ S, Nat.Prime s ∧ s ≠ 2 ∧ ¬s ∣ (∏ i, p i) ∧
      ¬s ∣ (∏ i, q i) ∧ ¬s ∣ (∏ i, q i) / (4 * ∏ i, p i)) :
    ∃ m : ℕ, 0 < m ∧ m < Nat.lcmUpto n ∧
      (∀ s ∈ S, m.factorization s = (Nat.lcmUpto n).factorization s) ∧
      (1 + g / n) * (sigma 1 (Nat.lcmUpto n) : ℝ) < (sigma 1 m : ℝ) := by
  let P := R p
  let Q := R q
  let L := Nat.lcmUpto n
  have pp : 0 < P := rp hp
  have qp : 0 < Q := rp hq
  have lp : 0 < L := Nat.lcmUpto_pos n
  have np : 0 < n := hn
  have p0 (i : Fin 3) := mp.monotone (show 0 ≤ i from Fin.zero_le _)
  have q0 (i : Fin 3) := mq.monotone (show 0 ≤ i from Fin.zero_le _)
  have p2 (i : Fin 3) := mp.monotone (show i ≤ 2 by omega)
  have q2 (i : Fin 3) := mq.monotone (show i ≤ 2 by omega)
  have sep (i j : Fin 3) : p i < q j := (p2 i).trans_lt (h2.trans_le (q0 j))
  have big : 2 < p 0 := by
    have u : n < p 0 ^ 2 := by
      exact_mod_cast (Real.sqrt_lt (by positivity) (by positivity)).mp h1
    have := (hp 0).two_le
    have := mp (show 0 < (2 : Fin 3) by decide)
    have := q2 0
    by_contra! bad
    have e : p 0 = 2 := by omega
    rw [e] at u
    omega
  have vp (i) : L.factorization (p i) = 1 :=
    valOne (hp i) (h1.trans_le (by exact_mod_cast p0 i)) ((sep i 2).trans h3)
  have vq (i) : L.factorization (q i) = 1 :=
    valOne (hq i) (h1.trans (by exact_mod_cast sep 0 i)) ((q2 i).trans_lt h3)
  have cpq : P.Coprime Q := Nat.Coprime.prod_left fun i _ =>
    Nat.Coprime.prod_right fun j _ =>
      (Nat.coprime_primes (hp i) (hq j)).mpr (sep i j).ne
  have c2 : Nat.Coprime 2 P := Nat.Coprime.prod_right fun i _ =>
    (Nat.coprime_primes Nat.prime_two (hp i)).mpr (big.trans_le (p0 i)).ne
  have oddQ : ¬ 2 ∣ Q := Nat.prime_two.coprime_iff_not_dvd.mp
    (Nat.Coprime.prod_right fun i _ =>
      (Nat.coprime_primes Nat.prime_two (hq i)).mpr (big.trans (sep 0 i)).ne)
  have pd : P ∣ L := divR hp mp fun i =>
    ((hp i).dvd_iff_one_le_factorization lp.ne').mpr (vp i).ge
  have qd : Q ∣ L := divR hq mq fun i =>
    ((hq i).dvd_iff_one_le_factorization lp.ne').mpr (vq i).ge
  -- Remove both squarefree products from the LCM.
  obtain ⟨a,ea⟩ := cpq.mul_dvd_of_dvd_of_dvd pd qd
  have ap : 0 < a := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at ea; omega
  have el : L = a * P * Q := by rw [ea]; ring
  have cq := splitC hq lp vq (show L = Q * (a*P) by rw [el]; ring)
  have cp : P.Coprime a := (splitC hp lp vp
    (show L = P * (Q*a) by rw [el]; ring)).of_dvd_right (dvd_mul_left _ _)
  have ba : 2 ^ a.factorization 2 ≤ n := by
    have ad : a ∣ L := ⟨P*Q,by rw [ea,mul_comm]⟩
    have u := (Nat.factorization_le_iff_dvd ap.ne' lp.ne').mpr ad 2
    change a.factorization 2 ≤ (Nat.lcmUpto n).factorization 2 at u
    rw [Nat.factorization_lcmUpto n Nat.prime_two] at u
    exact le_trans (Nat.pow_le_pow_right (by decide) u) (Nat.pow_log_le_self _ np.ne')
  let t := Q / (4*P)
  have pr : (0:ℝ) < P := by exact_mod_cast pp
  have qr : (0:ℝ) < Q := by exact_mod_cast qp
  have ep : 0 < ∏ i, (1 + (1 : ℝ) / (p i * (p i + 1))) :=
    Finset.prod_pos fun i _ => by have := (hp i).pos; positivity
  have fp : 0 < 1 + (3 : ℝ) / (8 * n) := by positivity
  have gp : 0 < (1 + g / n) * (∏ i, (1 + (1 : ℝ) / q i)) :=
    mul_pos (by positivity) (Finset.prod_pos fun i _ => by have := (hq i).pos; positivity)
  rw [← Nat.cast_prod, ← Nat.cast_prod] at h
  have rem : 0 < 1 - 4 * (P:ℝ) / Q :=
    pos_of_mul_pos_right (gp.trans_le h) (mul_pos ep fp).le
  have tp : 0 < t := by
    apply Nat.div_pos _ (by positivity)
    have u := (div_lt_iff₀ qr).mp (sub_pos.mp rem)
    rw [one_mul] at u
    exact_mod_cast u.le
  -- The lower bound from Euclidean division is strict because Q is odd.
  have small : t * (4*P) < Q := by
    refine lt_of_le_of_ne (Nat.div_mul_le_self _ _) ?_
    intro e
    apply oddQ
    rw [← e]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _) _
  refine ⟨t * (4*a*P^2), by positivity, ?_, ?_, ?_⟩
  · change _ < L
    rw [el]
    convert Nat.mul_lt_mul_of_pos_left small (show 0 < a*P by positivity) using 1
    ring
  · intro s hs
    obtain ⟨sp,s2,sP,sQ,st⟩ := fixed s hs
    have s4 : ¬ s ∣ 4 := by
      have c := (Nat.coprime_primes sp Nat.prime_two).mpr s2
      exact sp.coprime_iff_not_dvd.mp (c.pow_right 2)
    change _ = L.factorization s
    rw [show t * (4*a*P^2) = a * (t*4*P^2) by ring, el, mul_assoc a P Q]
    refine keep ap (by positivity) (by positivity) ?_ ?_
    · rw [sp.dvd_mul, sp.dvd_mul, pow_two, sp.dvd_mul]
      exact not_or.mpr ⟨not_or.mpr ⟨st,s4⟩,not_or.mpr ⟨sP,sP⟩⟩
    · rw [sp.dvd_mul]; exact not_or.mpr ⟨sP,sQ⟩
  · change (1 + g / n) * D L < D _
    apply lt_of_lt_of_le _ (ds tp)
    have c : Nat.Coprime (4*a) (P^2) :=
      ((c2.pow_left 2).mul_left cp.symm).pow_right 2
    rw [el, dm cq.symm, dm cp.symm, dm c, dq hq mq]
    have hu : (Q : ℝ) < t * (4 * (P:ℝ)) + 4 * P := by
      exact_mod_cast (Nat.lt_div_mul_add (a := Q) (b := 4*P) (by positivity))
    exact combine (dp ap) (dp pp) pr qr ep fp (by exact_mod_cast tp) h hu
      (four ap np ba) (dpp hp mp)
#print axioms deliver
