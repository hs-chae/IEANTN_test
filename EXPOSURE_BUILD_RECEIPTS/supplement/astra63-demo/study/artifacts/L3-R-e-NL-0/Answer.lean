import Mathlib
open ArithmeticFunction
open scoped BigOperators

noncomputable def D (n : ℕ) : ℝ := sigma 1 n

lemma Dpos {x : ℕ} (hx : 0 < x) : 0 < D x := by
  unfold D
  rw [sigma_one_apply]
  exact_mod_cast Finset.sum_pos (fun i hi => Nat.pos_of_mem_divisors hi)
    ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hx.ne'⟩⟩

lemma Dmul {x k : ℕ} (hx : 0 < x) (hk : 0 < k) :
    D x * k ≤ D (x*k) := by
  unfold D
  rw [sigma_one_apply, sigma_one_apply]
  norm_cast
  rw [Finset.sum_mul]
  have H : (∑ d ∈ x.divisors, d * k) = ∑ d ∈ x.divisors.image (· * k), d := by
    symm
    apply Finset.sum_image
    exact fun i _ j _ h => Nat.eq_of_mul_eq_mul_right hk h
  rw [H]
  apply Finset.sum_le_sum_of_subset
  intro d hd
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hd
  exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.mem_divisors.mp ha).1 (dvd_refl _),
    (Nat.mul_pos hx hk).ne'⟩

lemma shift {x p a b : ℕ} {c : ℝ} (hx : 0 < x) (hp : Nat.Prime p)
    (ha : x.factorization p = a)
    (hc : D (p^(a+b)) = D (p^a) * c) :
    D (x * p^b) = D x * c := by
  let y := x / p^a
  have hy : Nat.Coprime p y := by
    subst a
    exact Nat.coprime_ordCompl hp hx.ne'
  have he : p^a * y = x := by
    subst a
    exact Nat.ordProj_mul_ordCompl_eq_self x p
  have E (i : ℕ) : D (p^i * y) = D (p^i) * D y := by
    unfold D
    rw [isMultiplicative_sigma.map_mul_of_coprime (hy.pow_left i), Nat.cast_mul]
  rw [show x * p^b = p^(a+b) * y by rw [pow_add, mul_right_comm, he], E, hc,
    mul_right_comm, ← E, he]

variable {f : Fin 3 → ℕ}
lemma pp (hf : ∀ i, Nat.Prime (f i)) (t : Finset (Fin 3)) :
    0 < ∏ i ∈ t, f i := Finset.prod_pos fun i _ => (hf i).pos

lemma miss (hf : ∀ i, Nat.Prime (f i)) {s : ℕ} (t : Finset (Fin 3))
    (h : ∀ i ∈ t, f i ≠ s) : (∏ i ∈ t, f i).factorization s = 0 := by
  rw [Nat.factorization_prod_apply (fun i _ => (hf i).ne_zero)]
  exact Finset.sum_eq_zero fun i hi => by
    rw [(hf i).factorization, Finsupp.single_eq_of_ne (h i hi).symm]

lemma hit (hf : ∀ i, Nat.Prime (f i)) (mf : StrictMono f) (i : Fin 3) :
    (∏ j, f j).factorization (f i) = 1 := by
  rw [Nat.factorization_prod_apply (fun j _ => (hf j).ne_zero),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i), (hf i).factorization_self]
  intro j _ h
  rw [(hf j).factorization, Finsupp.single_eq_of_ne (mf.injective.ne h).symm]

lemma batch (hf : ∀ i, Nat.Prime (f i)) (mf : StrictMono f)
    {x a : ℕ} (hx : 0 < x) (ha : ∀ i, x.factorization (f i) = a)
    (c : Fin 3 → ℝ)
    (hc : ∀ i, D (f i ^ (a+1)) = D (f i ^ a) * (f i * c i : ℝ)) :
    D (x * ∏ i, f i) = D x * (∏ i, (f i : ℝ)) * ∏ i, c i := by
  suffices H : ∀ t : Finset (Fin 3), D (x * ∏ i ∈ t, f i) =
      D x * ∏ i ∈ t, ((f i : ℝ) * c i) by
    rw [H, Finset.prod_mul_distrib, mul_assoc]
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have e : (x * ∏ j ∈ t, f j).factorization (f i) = a := by
      rw [Nat.factorization_mul hx.ne' (pp hf t).ne', Finsupp.add_apply, ha,
        miss hf t (fun j hj => mf.injective.ne (by rintro rfl; contradiction)), add_zero]
    have z := shift (Nat.mul_pos hx (pp hf t)) (hf i) e (hc i)
    rw [pow_one, ih] at z
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_comm (f i),
      ← mul_assoc, z]
    ring

lemma smallD {p : ℕ} (hp : Nat.Prime p) :
    D (p^(0+1)) = D (p^0) * (p * (1 + (1:ℝ)/p)) ∧
    D (p^(1+1)) = D (p^1) * (p * (1 + (1:ℝ)/(p*(p+1)))) := by
  have := hp.pos
  unfold D
  simp only [sigma_apply_prime_pow hp]
  norm_num [Finset.sum_range_succ]
  constructor <;> field_simp <;> ring

lemma twoD (a : ℕ) : D (2^a) = 2 * (2:ℝ)^a - 1 := by
  unfold D
  rw [sigma_apply_prime_pow Nat.prime_two]
  simp only [mul_one, Nat.geomSum_eq (le_refl 2), Nat.reduceSub, Nat.div_one,
    Nat.cast_sub (by exact Nat.one_le_iff_ne_zero.mpr (by positivity) : 1 ≤ 2^(a+1))]
  push_cast
  ring

lemma boost {x n : ℕ} (hx : 0 < x) (hn : 0 < n)
    (e : x.factorization 2 = Nat.log 2 n) :
    D x * 4 * (1 + 3 / (8 * n)) ≤ D (x * 4) := by
  let a := Nat.log 2 n
  have u := Dpos (show 0 < 2^a by positivity)
  have v : D (2^a) ≤ 2 * (n : ℝ) := by
    have w : (2:ℝ)^a ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
    rw [twoD]; linarith
  have t : D (2^(a+2)) = D (2^a) * (4 + 3 / D (2^a)) := by
    rw [mul_add, mul_div_cancel₀ _ u.ne', twoD, twoD]
    ring
  rw [show (4:ℕ) = 2^2 by decide, shift hx Nat.prime_two e t, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Dpos hx).le
  change 4 * (1 + 3 / (8 * (n:ℝ))) ≤ 4 + 3 / D (2^a)
  field_simp
  linarith

lemma finishD {P Q k A T U V W Y : ℝ}
    (hA : 0 < A) (hQ : 0 < Q) (hU : 0 < U) (hV : 0 < V)
    (h : T * W ≤ U * V * (1 - 4 * P / Q))
    (hk : Q < k * (4 * P) + 4 * P)
    (hY : A * P * U * 4 * V * k ≤ Y) :
    T * (A * Q * W) < Y := by
  apply lt_of_lt_of_le _ hY
  calc
    _ = A * Q * (T * W) := by ring
    _ ≤ A * Q * (U * V * (1 - 4 * P / Q)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = A * U * V * (Q - 4 * P) := by field_simp
    _ < A * U * V * (k * (4 * P)) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ = _ := by ring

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
  let k := Q / (4 * P)
  let A := L / Q
  have lp : 0 < L := Nat.lcmUpto_pos n
  have ps : 0 < P := pp hp _
  have qs : 0 < Q := pp hq _
  have sep (i j : Fin 3) : p i < q j :=
    lt_of_le_of_lt (mp.monotone (Fin.le_last i))
      (lt_of_lt_of_le h2 (mq.monotone (Fin.zero_le j)))
  have qb (i : Fin 3) : q i < n :=
    lt_of_le_of_lt (mq.monotone (Fin.le_last i)) h3
  have sq : n < p 0 ^ 2 := by
    exact_mod_cast (Real.sqrt_lt (by positivity) (by positivity)).mp h1
  have big (i : Fin 3) : 2 < p i := by
    have := (hp 0).two_le
    have := sep 0 0
    have := qb 0
    have := mq (show (0:Fin 3) < 2 by decide)
    have h0 : 2 < p 0 := by
      by_contra! hh
      have e : p 0 = 2 := by omega
      rw [e] at sq
      omega
    exact lt_of_lt_of_le h0 (mp.monotone (Fin.zero_le i))
  have fac (r : ℕ) (hr : Nat.Prime r) (lo : p 0 ≤ r) (hi : r < n) :
      L.factorization r = 1 := by
    rw [Nat.factorization_lcmUpto n hr]
    exact Nat.log_eq_of_pow_le_of_lt_pow (by simpa using hi.le)
      (lt_of_lt_of_le sq (Nat.pow_le_pow_left lo 2))
  have fq (i : Fin 3) : L.factorization (q i) = 1 :=
    fac _ (hq i) (sep 0 i).le (qb i)
  have dv : Q ∣ L := by
    apply (Nat.factorization_le_iff_dvd qs.ne' lp.ne').mp
    intro s
    by_cases hs : ∃ i, q i = s
    · obtain ⟨i,rfl⟩ := hs
      exact le_of_eq ((hit hq mq i).trans (fq i).symm)
    · rw [show Q.factorization s = 0 from miss hq _ (fun i _ h => hs ⟨i,h⟩)]
      exact Nat.zero_le _
  have eq : A * Q = L := Nat.div_mul_cancel dv
  have ap : 0 < A := Nat.div_pos (Nat.le_of_dvd lp dv) qs
  have fa (s : ℕ) : A.factorization s = L.factorization s - Q.factorization s := by
    rw [← Finsupp.tsub_apply, ← Nat.factorization_div dv]
  have aq (i : Fin 3) : A.factorization (q i) = 0 := by
    rw [fa, fq, show Q.factorization (q i) = 1 from hit hq mq i, tsub_self]
  have af (i : Fin 3) : A.factorization (p i) = 1 := by
    rw [fa, fac _ (hp i) (mp.monotone (Fin.zero_le i)) ((sep i 0).trans (qb 0)),
      show Q.factorization (p i) = 0 from miss hq _ (fun j _ => (sep i j).ne'), tsub_zero]
  have tq : Q.factorization 2 = 0 :=
    miss hq _ fun i _ => ((big 0).trans (sep 0 i)).ne'
  have tf : (A * P).factorization 2 = Nat.log 2 n := by
    rw [Nat.factorization_mul ap.ne' ps.ne', Finsupp.add_apply, fa, tq,
      show P.factorization 2 = 0 from miss hp _ (fun i _ => (big i).ne'),
      tsub_zero, add_zero]
    exact Nat.factorization_lcmUpto n Nat.prime_two
  let U := ∏ i, (1 + (1 : ℝ) / (p i * (p i + 1)))
  let W := ∏ i, (1 + (1 : ℝ) / q i)
  have up : 0 < U := Finset.prod_pos fun i _ => by have := (hp i).pos; positivity
  have wp : 0 < W := Finset.prod_pos fun i _ => by have := (hq i).pos; positivity
  have pr : (P : ℝ) = ∏ i, (p i : ℝ) := by simp [P]
  have qr : (Q : ℝ) = ∏ i, (q i : ℝ) := by simp [Q]
  rw [← pr, ← qr] at h
  have np : 0 < n := hn
  have kp : 0 < k := by
    apply Nat.div_pos _ (by positivity)
    by_contra! hlt
    have u : (Q:ℝ) < 4 * P := by exact_mod_cast hlt
    have v : 1 - 4 * P / (Q:ℝ) ≤ 0 :=
      sub_nonpos.mpr ((le_div_iff₀ (by positivity)).mpr (by simpa using u.le))
    exact (not_lt_of_ge (h.trans (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg up.le (by positivity)) v))) (mul_pos (by positivity) wp)
  have bp : 0 < A * P * 4 := by positivity
  refine ⟨A * P * 4 * k, Nat.mul_pos bp kp, ?_, ?_, ?_⟩
  · have z : 4 * P * k < Q := by
      refine lt_of_le_of_ne (Nat.mul_div_le Q (4 * P)) ?_
      intro he
      have d : 2 ∣ Q := he ▸ (show 2 ∣ 4 * P * k from
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _)
      exact (Nat.prime_two.factorization_pos_of_dvd qs.ne' d).ne' tq
    calc
      _ = A * (4 * P * k) := by ring
      _ < A * Q := Nat.mul_lt_mul_of_pos_left z ap
      _ = _ := eq
  · intro s hs
    obtain ⟨hs',ne,dP,dQ,dk⟩ := fixed s hs
    have d4 : ¬s ∣ 4 := by
      rw [show (4:ℕ) = 2 * 2 by decide, hs'.dvd_mul]
      have nd := hs'.coprime_iff_not_dvd.mp ((Nat.coprime_primes hs' Nat.prime_two).mpr ne)
      simp [nd]
    change ¬ s ∣ P at dP
    change ¬ s ∣ Q at dQ
    change ¬ s ∣ k at dk
    rw [Nat.factorization_mul bp.ne' kp.ne',
      Nat.factorization_mul (Nat.mul_pos ap ps).ne' (by decide : (4:ℕ) ≠ 0),
      Nat.factorization_mul ap.ne' ps.ne']
    simp only [Finsupp.add_apply, fa, Nat.factorization_eq_zero_of_not_dvd d4,
      Nat.factorization_eq_zero_of_not_dvd dP, Nat.factorization_eq_zero_of_not_dvd dQ,
      Nat.factorization_eq_zero_of_not_dvd dk, add_zero, tsub_zero]
    rfl
  · have ed : D L = D A * Q * W := by
      rw [← eq, qr]
      exact batch hq mq ap aq _ (fun i => (smallD (hq i)).1)
    have ep : D (A * P) = D A * P * U := by
      rw [pr]
      exact batch hp mp ap af _ (fun i => (smallD (hp i)).2)
    change (1 + g / n) * D L < D (A * P * 4 * k)
    rw [ed]
    apply finishD (Dpos ap) (by positivity) up (by positivity) h
      (k := (k:ℝ))
    · exact_mod_cast (Nat.lt_div_mul_add (a := Q) (by positivity : 0 < 4 * P))
    · rw [← ep]
      exact (mul_le_mul_of_nonneg_right (boost (Nat.mul_pos ap ps) np tf)
        (Nat.cast_nonneg k)).trans (Dmul bp kp)

#print axioms deliver
