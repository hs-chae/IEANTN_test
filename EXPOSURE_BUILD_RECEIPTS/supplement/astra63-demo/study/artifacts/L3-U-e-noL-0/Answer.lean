import Mathlib

open ArithmeticFunction
open scoped BigOperators

noncomputable def D (a : ℕ) : ℝ := sigma 1 a

lemma dp {a : ℕ} (ha : 0 < a) : 0 < D a := by
  unfold D
  exact_mod_cast sigma_pos 1 a ha.ne'

lemma dm {a b : ℕ} (h : a.Coprime b) : D (a*b) = D a * D b := by
  unfold D
  rw [isMultiplicative_sigma.map_mul_of_coprime h, Nat.cast_mul]

lemma shift {a p e t : ℕ} (ha : 0 < a) (hp : Nat.Prime p)
    (he : a.factorization p = e) (c : ℝ)
    (hc : D (p^(t+e)) = D (p^e) * c) :
    D (a*p^t) = D a * c := by
  have h := Nat.coprime_ordCompl hp ha.ne'
  have k := Nat.ordProj_mul_ordCompl_eq_self a p
  rw [he] at h k
  generalize a / p^e = b at h k
  rw [← k, show p^e*b*p^t = p^(t+e)*b by rw [pow_add]; ring,
    dm (h.pow_left _), dm (h.pow_left _), hc]
  ring

lemma fzero {a p : ℕ} (hp : Nat.Prime p) (h : p.Coprime a) :
    a.factorization p = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp h)

lemma pp {r : Fin 3 → ℕ} (hr : ∀ i, Nat.Prime (r i)) (T : Finset (Fin 3)) :
    0 < ∏ i ∈ T, r i := Finset.prod_pos fun i _ => (hr i).pos

lemma many {a e : ℕ} (ha : 0 < a) {r : Fin 3 → ℕ} (hr : ∀ i, Nat.Prime (r i))
    (mr : StrictMono r) (he : ∀ i, a.factorization (r i) = e)
    (F : Fin 3 → ℝ)
    (hf : ∀ i, D (r i ^ (1+e)) = D (r i ^ e) * (r i * F i)) :
    D (a * ∏ i, r i) = D a * (↑(∏ i, r i : ℕ) : ℝ) * ∏ i, F i := by
  generalize (Finset.univ : Finset (Fin 3)) = T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have ht := pp hr T
    have u : (r i).Coprime (∏ j ∈ T, r j) := by
      apply Nat.Coprime.prod_right
      intro j hj
      exact (Nat.coprime_primes (hr i) (hr j)).mpr
        (mr.injective.ne (by rintro rfl; contradiction))
    have v : (a * ∏ j ∈ T, r j).factorization (r i) = e := by
      rw [Nat.factorization_mul ha.ne' ht.ne', Finsupp.add_apply, he, fzero (hr i) u, add_zero]
    have w := shift (t := 1) (Nat.mul_pos ha ht) (hr i) v _ (hf i)
    rw [pow_one] at w
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_comm (r i), ← mul_assoc, w, ih, Nat.cast_mul]
    ring

lemma divall {a : ℕ} {r : Fin 3 → ℕ} (hr : ∀ i, Nat.Prime (r i))
    (mr : StrictMono r) (hd : ∀ i, r i ∣ a) (T : Finset (Fin 3)) : (∏ i ∈ T, r i) ∣ a := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (hd i) ih
    apply Nat.Coprime.prod_right
    intro j hj
    exact (Nat.coprime_primes (hr i) (hr j)).mpr
      (mr.injective.ne (by rintro rfl; contradiction))

lemma sf {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    D (p^e) = ∑ j ∈ Finset.range (e+1), (p:ℝ)^j := by
  simp [D, sigma_apply_prime_pow hp]

lemma f1 {p : ℕ} (hp : Nat.Prime p) :
    D (p^(1+1)) = D (p^1) * (p * (1 + (1:ℝ)/(p*(p+1)))) := by
  have h : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [sf hp, sf hp]
  norm_num [Finset.sum_range_succ]
  field_simp
  ring

lemma f0 {p : ℕ} (hp : Nat.Prime p) :
    D (p^(1+0)) = D (p^0) * (p * (1 + (1:ℝ)/p)) := by
  have h : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [sf hp, sf hp]
  norm_num [Finset.sum_range_succ]
  field_simp
  ring

lemma two (e : ℕ) : D (2^e) = 2 * (2:ℝ)^e - 1 := by
  rw [sf Nat.prime_two]
  have h := geom_sum_mul (2:ℝ) (e+1)
  norm_num [pow_succ] at *
  linarith

lemma boost {a n : ℕ} (ha : 0 < a) (hn : 1 ≤ n)
    (he : a.factorization 2 = Nat.log 2 n) :
    D a * 4 * (1 + 3 / (8 * (n:ℝ))) ≤ D (a*4) := by
  let e := Nat.log 2 n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht : (2:ℝ)^e ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have hd := dp (show 0 < (2:ℕ)^e by positivity)
  have h := shift (t := 2) ha Nat.prime_two he (D (2^(2+e)) / D (2^e))
    (mul_div_cancel₀ _ hd.ne').symm
  rw [show a * 4 = a * 2^2 by norm_num, h, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (dp ha).le
  apply (le_div_iff₀ hd).mpr
  rw [two, two, pow_add]
  field_simp
  nlinarith

lemma stretch {a k : ℕ} (ha : 0 < a) (hk : 0 < k) :
    D a * k ≤ D (a*k) := by
  unfold D
  norm_cast
  rw [sigma_one_apply, sigma_one_apply, Finset.sum_mul]
  have h : a.divisors.image (· * k) ⊆ (a*k).divisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right (Nat.mem_divisors.mp hd).1 k,
      (Nat.mul_pos ha hk).ne'⟩
  have u := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) h
  rw [Finset.sum_image (by intro i _ j _ hij; exact Nat.eq_of_mul_eq_mul_right hk hij)] at u
  exact u

lemma compareR {P Q A B C X r k : ℝ} (_hp : 0 < P) (hq : 0 < Q)
    (ha : 0 < A) (hc : 0 < C) (hx : 0 < X)
    (hf : Q < 4 * P * (k+1))
    (h : r * B ≤ A * C * (1 - 4*P/Q)) :
    r * (X * Q * B) < X * P * A * 4 * C * k := by
  calc
    _ = X * Q * (r * B) := by ring
    _ ≤ X * Q * (A * C * (1 - 4*P/Q)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = X * A * C * (Q - 4 * P) := by field_simp
    _ < X * A * C * (4 * P * k) := by
      apply mul_lt_mul_of_pos_left _ (by positivity)
      linarith
    _ = _ := by ring

set_option maxHeartbeats 1200000

open ArithmeticFunction
open scoped BigOperators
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
  let L := Nat.lcmUpto n
  let P := ∏ i, p i
  let Q := ∏ i, q i
  let a := L / Q
  let k := Q / (4*P)
  let A := ∏ i, (1 + (1:ℝ)/(p i * (p i + 1)))
  let B := ∏ i, (1 + (1:ℝ)/q i)
  have hl : 0 < L := Nat.lcmUpto_pos n
  have hP : 0 < P := pp hp _
  have hQ : 0 < Q := pp hq _
  have ps (i) : p 0 ≤ p i := mp.monotone (Fin.zero_le i)
  have pe (i) : p i ≤ p 2 := mp.monotone (by omega)
  have qs (i) : q 0 ≤ q i := mq.monotone (Fin.zero_le i)
  have qe (i) : q i ≤ q 2 := mq.monotone (by omega)
  have sq : n < p 0 ^ 2 := by
    have t := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rw [Real.sq_sqrt (by positivity)] at t
    exact_mod_cast t
  have pbig (i) : 2 < p i := by
    have u := mp (by decide : (0:Fin 3) < 1)
    have v := mp (by decide : (1:Fin 3) < 2)
    have w := (hp 0).two_le
    have := qs 2
    have := ps i
    by_contra! z
    have zz : p 0 = 2 := by omega
    rw [zz] at sq
    omega
  have qbig (i) : 2 < q i := (pbig 2).trans (h2.trans_le (qs i))
  have once (x : ℕ) (hx : Nat.Prime x) (lo : p 0 ≤ x) (hi : x ≤ n) :
      L.factorization x = 1 := by
    rw [Nat.factorization_lcmUpto n hx]
    exact Nat.log_eq_of_pow_le_of_lt_pow (by simpa) (sq.trans_le (Nat.pow_le_pow_left lo 2))
  have oq (i) : L.factorization (q i) = 1 :=
    once _ (hq i) ((pe 0).trans (h2.le.trans (qs i))) ((qe i).trans h3.le)
  have dv : Q ∣ L := divall hq mq (fun i =>
    ((hq i).dvd_iff_one_le_factorization hl.ne').mpr (oq i).ge) _
  have eq : a * Q = L := Nat.div_mul_cancel dv
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hl dv) hQ
  have aq (i) : a.factorization (q i) = 0 := by
    have t : 1 ≤ Q.factorization (q i) :=
      ((hq i).dvd_iff_one_le_factorization hQ.ne').mp
        (Finset.dvd_prod_of_mem q (Finset.mem_univ i))
    unfold a
    rw [Nat.factorization_div dv, Finsupp.tsub_apply, oq]
    omega
  have ap (i) : a.factorization (p i) = 1 := by
    have cp : (p i).Coprime Q := Nat.Coprime.prod_right fun j _ =>
      (Nat.coprime_primes (hp i) (hq j)).mpr
        (((pe i).trans_lt (h2.trans_le (qs j))).ne)
    unfold a
    rw [Nat.factorization_div dv, Finsupp.tsub_apply, fzero (hp i) cp, tsub_zero]
    exact once _ (hp i) (ps i) ((pe i).trans (h2.le.trans ((qe 0).trans h3.le)))
  have cq : Nat.Coprime 2 Q := Nat.Coprime.prod_right fun i _ =>
    (Nat.coprime_primes Nat.prime_two (hq i)).mpr (qbig i).ne
  have cp : Nat.Coprime 2 P := Nat.Coprime.prod_right fun i _ =>
    (Nat.coprime_primes Nat.prime_two (hp i)).mpr (pbig i).ne
  have he : (a*P).factorization 2 = Nat.log 2 n := by
    rw [Nat.factorization_mul ha.ne' hP.ne', Finsupp.add_apply, fzero Nat.prime_two cp, add_zero]
    unfold a
    rw [Nat.factorization_div dv, Finsupp.tsub_apply, fzero Nat.prime_two cq, tsub_zero,
      Nat.factorization_lcmUpto n Nat.prime_two]
  have dL : D L = D a * Q * B := by
    rw [← eq]
    exact many ha hq mq aq (fun i => 1 + (1:ℝ)/q i) (fun i => f0 (hq i))
  have dP : D (a*P) = D a * P * A :=
    many ha hp mp ap (fun i => 1 + (1:ℝ)/(p i * (p i + 1))) (fun i => f1 (hp i))
  have hA : 0 < A := by
    apply Finset.prod_pos
    intro i _
    positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hf : (Q:ℝ) < 4 * P * ((k:ℝ)+1) := by
    exact_mod_cast (show Q < 4 * P * (k+1) from Nat.lt_mul_div_succ Q (by positivity))
  have bound : (1 + g/n) * D L <
      D (a*P) * 4 * (1 + 3 / (8 * (n:ℝ))) * k := by
    rw [dL, dP]
    apply compareR (by positivity) (by positivity) hA (by positivity) (dp ha) hf
    unfold P Q
    rw [Nat.cast_prod, Nat.cast_prod]
    exact h
  have hk : 0 < k := by
    have u := dp hl
    have z : 0 < (1 + g/n) * D L := by positivity
    by_contra! hle
    rw [Nat.eq_zero_of_le_zero hle, Nat.cast_zero, mul_zero] at bound
    exact (not_lt_of_ge z.le) bound
  have small : k * (4*P) < Q := by
    refine lt_of_le_of_ne (Nat.div_mul_le_self _ _) ?_
    intro hh
    apply Nat.prime_two.coprime_iff_not_dvd.mp cq
    rw [← hh]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) P) k
  have hap := Nat.mul_pos ha hP
  have hb : 0 < a * P * 4 := by positivity
  refine ⟨a*P*4*k, Nat.mul_pos hb hk, ?_, ?_, ?_⟩
  · change _ < L
    rw [← eq, show a * P * 4 * k = a * (k * (4*P)) by ring]
    exact Nat.mul_lt_mul_of_pos_left small ha
  · intro s hs
    obtain ⟨pr, ne, np, nq, nk⟩ := fixed s hs
    have four : Nat.Coprime s 4 := by
      exact ((Nat.coprime_primes pr Nat.prime_two).mpr ne).pow_right 2
    change _ = L.factorization s
    rw [← eq, Nat.factorization_mul hb.ne' hk.ne', Nat.factorization_mul hap.ne' (by decide : (4:ℕ) ≠ 0),
      Nat.factorization_mul ha.ne' hP.ne', Nat.factorization_mul ha.ne' hQ.ne']
    change ¬s ∣ P at np
    change ¬s ∣ Q at nq
    change ¬s ∣ k at nk
    simp only [Finsupp.add_apply, fzero pr four, Nat.factorization_eq_zero_of_not_dvd np,
      Nat.factorization_eq_zero_of_not_dvd nq, Nat.factorization_eq_zero_of_not_dvd nk, add_zero]
  · exact bound.trans_le ((mul_le_mul_of_nonneg_right (boost hap hn he)
      (Nat.cast_nonneg k)).trans (stretch hb hk))

#print axioms deliver
