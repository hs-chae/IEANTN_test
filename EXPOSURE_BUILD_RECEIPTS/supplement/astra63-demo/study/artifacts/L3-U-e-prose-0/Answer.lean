import Mathlib
open ArithmeticFunction Finset
open scoped BigOperators
set_option maxHeartbeats 1000000

private lemma scale {u x : ℕ} (hu : 0 < u) (hx : 0 < x) :
    (u : ℝ) * sigma 1 x ≤ (sigma 1 (u*x) : ℝ) := by
  suffices u * sigma 1 x ≤ sigma 1 (u*x) by exact_mod_cast this
  rw [sigma_one_apply, sigma_one_apply, mul_sum]
  have sub : x.divisors.image (u * ·) ⊆ (u*x).divisors := by
    intro y hy
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hy
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_left _ (Nat.mem_divisors.mp hd).1,
      (Nat.mul_pos hu hx).ne'⟩
  have H := sum_le_sum_of_subset (f := fun i : ℕ => i) sub
  rw [sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hu h)] at H
  exact H

private lemma splitSig {x r : ℕ} (hx : 0 < x) (hr : r.Prime) (k : ℕ)
    (hk : x.factorization r = k) (j : ℕ) :
    sigma 1 (r^j*x) = sigma 1 (r^(j+k)) * sigma 1 (x / r^k) := by
  subst k
  have h := Nat.ordProj_mul_ordCompl_eq_self x r
  rw [show r^j*x = r^(j+x.factorization r)*(x / r^x.factorization r) by
        rw [pow_add, mul_assoc, h]]
  exact isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hr hx.ne').pow_left _)

private lemma twoGain {n x : ℕ} (hn : 1 ≤ n) (hx : 0 < x)
    (hv : x.factorization 2 = Nat.log 2 n) :
    4 * (1 + (3:ℝ)/(8*n)) * sigma 1 x ≤ (sigma 1 (4*x) : ℝ) := by
  have f (k : ℕ) : sigma 1 (2^k) + 1 = 2*2^k := by
    simp only [sigma_apply_prime_pow Nat.prime_two, mul_one]
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, pow_succ]; omega
  have e := splitSig hx Nat.prime_two _ hv 0
  simp only [pow_zero, one_mul, zero_add] at e
  rw [e, show 4*x = 2^2*x by norm_num, splitSig hx Nat.prime_two _ hv 2,
    Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  let k := Nat.log 2 n
  have b : sigma 1 (2^k) ≤ 2*n := by
    have := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    have := f k
    unfold k at *
    omega
  have a : sigma 1 (2^(2+k)) = 4*sigma 1 (2^k)+3 := by
    have h := f (2+k)
    rw [pow_add] at h ⊢
    norm_num at h ⊢
    have := f k
    omega
  rw [a]
  push_cast
  have br : (sigma 1 (2^k) : ℝ) ≤ 2*n := by exact_mod_cast b
  have np : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
  linarith

private lemma avoid {s : ℕ} (hs : s.Prime) {p : Fin 3 → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (t : Finset (Fin 3))
    (h : ∀ i ∈ t, s ≠ p i) : ¬s ∣ t.prod p := by
  intro d
  obtain ⟨i, hi, hd⟩ := ((Nat.prime_iff.mp hs).dvd_finsetProd_iff p).mp d
  exact h i hi ((Nat.prime_dvd_prime_iff_eq hs (hp i)).mp hd)

private lemma onProd {p : Fin 3 → ℕ} (hp : ∀ i, Nat.Prime (p i))
    (mp : StrictMono p) (i : Fin 3) :
    (∏ j, p j).factorization (p i) = 1 := by
  rw [Nat.factorization_prod (fun j _ => (hp j).ne_zero), Finsupp.finsetSum_apply,
    sum_eq_single i]
  · simp [(hp i).factorization]
  · intro j _ h
    exact Nat.factorization_eq_zero_of_not_dvd (fun d =>
      h (mp.injective ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp d).symm))
  · simp

private lemma boost {x k : ℕ} (hx : 0 < x) {p : Fin 3 → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (mp : StrictMono p)
    (hv : ∀ i, x.factorization (p i) = k)
    (F : Fin 3 → ℝ)
    (hf : ∀ i, (sigma 1 (p i ^ (1+k)) : ℝ) =
      p i * F i * sigma 1 (p i ^ k)) (t : Finset (Fin 3)) :
    (sigma 1 (t.prod p*x) : ℝ) = (t.prod p : ℕ) * t.prod F * sigma 1 x := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have ht : 0 < t.prod p := prod_pos fun j _ => (hp j).pos
    have v : (t.prod p*x).factorization (p i) = k := by
      rw [Nat.factorization_mul ht.ne' hx.ne', Finsupp.add_apply, hv,
        Nat.factorization_eq_zero_of_not_dvd (avoid (hp i) hp t
          (fun j hj e => hi ((mp.injective e).symm ▸ hj))), zero_add]
    have z := splitSig (Nat.mul_pos ht hx) (hp i) k v 0
    simp only [pow_zero, one_mul, zero_add] at z
    have y := splitSig (Nat.mul_pos ht hx) (hp i) k v 1
    rw [pow_one] at y
    rw [prod_insert hi, prod_insert hi, mul_assoc, y, Nat.cast_mul, hf,
      Nat.cast_mul, show (p i : ℝ) * (t.prod p : ℕ) * (F i * t.prod F) * sigma 1 x =
        p i * F i * ((t.prod p : ℕ) * t.prod F * sigma 1 x) by ring,
      ← ih, z, Nat.cast_mul]
    ring

private lemma compareGain {G A B C P Q U X Y : ℝ}
    (ha : 0 < A) (hc : 0 < C) (hq : 0 < Q) (hu : 0 < U) (hx : 0 < X)
    (h : G * B ≤ A*C*(1-4*P/Q)) (hr : Q < 4*P*(U+1))
    (hy : 4*C*(P*A*X) ≤ Y) :
    G * (Q*B*X) < U * Y := by
  calc
    _ = G*B*(Q*X) := by ring
    _ ≤ A*C*(1-4*P/Q)*(Q*X) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = (Q-4*P)*(A*C*X) := by field_simp
    _ < 4*P*U*(A*C*X) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = U*(4*C*(P*A*X)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hy hu.le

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
  let P := ∏ i, p i
  let Q := ∏ i, q i
  let L := Nat.lcmUpto n
  let x := L / Q
  let u := Q / (4*P)
  let a (i : Fin 3) := 1 + (1:ℝ) / (p i * (p i + 1))
  let b (i : Fin 3) := 1 + (1:ℝ) / q i
  let A := ∏ i, a i
  let B := ∏ i, b i
  let C := 1 + (3:ℝ)/(8*n)
  have pp : 0 < P := prod_pos fun i _ => (hp i).pos
  have qp : 0 < Q := prod_pos fun i _ => (hq i).pos
  have lp : 0 < L := Nat.lcmUpto_pos n
  have ap : 0 < A := prod_pos fun i _ => by unfold a; positivity
  have bp : 0 < B := prod_pos fun i _ => by unfold b; positivity
  have cp : 0 < C := by unfold C; positivity
  rw [← Nat.cast_prod p, ← Nat.cast_prod q] at h
  change (1+g/n)*B ≤ A*C*(1-4*(P:ℝ)/Q) at h
  have pq : 4*P < Q := by
    have e : 0 < 1 - 4*(P:ℝ)/Q := pos_of_mul_pos_right
      (lt_of_lt_of_le (by positivity) h) (by positivity)
    have := (div_lt_one (show (0:ℝ) < Q by positivity)).mp (sub_pos.mp e)
    exact_mod_cast this
  have up : 0 < u := Nat.div_pos pq.le (by positivity)
  have sep (i j : Fin 3) : p i < q j :=
    lt_of_le_of_lt (mp.monotone (show i ≤ 2 by omega))
      (lt_of_lt_of_le h2 (mq.monotone (Fin.zero_le j)))
  have qn (j : Fin 3) : q j < n :=
    lt_of_le_of_lt (mq.monotone (show j ≤ 2 by omega)) h3
  have sq : n < (p 0)^2 := by
    have := (Real.sqrt_lt (by positivity) (by positivity : (0:ℝ) ≤ p 0)).mp h1
    exact_mod_cast this
  have big : 2 < p 0 := by
    have := (hp 0).two_le
    have := sep 0 0
    have := mq (show 0 < (2 : Fin 3) by decide)
    by_contra! e
    rw [show p 0 = 2 by omega] at sq
    norm_num at sq
    omega
  have oddP : ¬2 ∣ P := avoid Nat.prime_two hp univ
    (fun i _ => (big.trans_le (mp.monotone (Fin.zero_le i))).ne)
  have oddQ : ¬2 ∣ Q := avoid Nat.prime_two hq univ
    (fun i _ => (big.trans (sep 0 i)).ne)
  have small : 4*P*u < Q := by
    refine lt_of_le_of_ne (Nat.mul_div_le Q (4*P)) ?_
    intro e
    apply oddQ
    rw [← e]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _) _
  have val (r : ℕ) (hr : r.Prime) (lo : p 0 ≤ r) (hi : r < n) :
      L.factorization r = 1 := by
    rw [Nat.factorization_lcmUpto n hr, Nat.log_eq_one_iff]
    exact ⟨sq.trans_le (by rw [pow_two]; exact Nat.mul_le_mul lo lo), hr.one_lt, hi.le⟩
  have vq (i) := val _ (hq i) (sep 0 i).le (qn i)
  have d : Q ∣ L := by
    apply (Nat.factorization_le_iff_dvd qp.ne' lp.ne').mp
    intro r
    by_cases hr : r.Prime
    · by_cases hd : r ∣ Q
      · obtain ⟨i, _, hi⟩ := ((Nat.prime_iff.mp hr).dvd_finsetProd_iff q).mp hd
        rw [(Nat.prime_dvd_prime_iff_eq hr (hq i)).mp hi, vq, onProd hq mq]
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Nat.zero_le _
    · rw [(Nat.factorization_eq_zero_iff Q r).mpr (.inl hr)]
      exact Nat.zero_le _
  have eq : Q*x = L := Nat.mul_div_cancel' d
  have xp : 0 < x := Nat.div_pos (Nat.le_of_dvd lp d) qp
  have y : 0 < P*x := by positivity
  have z : 0 < 4*(P*x) := by positivity
  refine ⟨u*(4*(P*x)), by positivity, ?_, ?_, ?_⟩
  · change _ < L
    rw [← eq, show u*(4*(P*x)) = 4*P*u*x by ring]
    exact Nat.mul_lt_mul_of_pos_right small xp
  · intro s hs
    obtain ⟨pr, ne, np, nq, nu⟩ := fixed s hs
    change ¬s ∣ P at np
    change ¬s ∣ Q at nq
    change ¬s ∣ u at nu
    have nf : ¬s ∣ 4 := by
      intro e
      exact ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp
        (pr.dvd_of_dvd_pow (n := 2) e))
    rw [Nat.factorization_mul up.ne' z.ne', Nat.factorization_mul (by decide : 4 ≠ 0) y.ne',
      Nat.factorization_mul pp.ne' xp.ne', show x = L/Q from rfl, Nat.factorization_div d]
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Nat.factorization_eq_zero_of_not_dvd nu,
      Nat.factorization_eq_zero_of_not_dvd nf, Nat.factorization_eq_zero_of_not_dvd np,
      Nat.factorization_eq_zero_of_not_dvd nq, zero_add, tsub_zero]
    rfl
  · have v2 : (P*x).factorization 2 = Nat.log 2 n := by
      rw [Nat.factorization_mul pp.ne' xp.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd oddP, zero_add]
      unfold x L
      rw [Nat.factorization_div d, Finsupp.tsub_apply,
        Nat.factorization_eq_zero_of_not_dvd oddQ, tsub_zero, Nat.factorization_lcmUpto n Nat.prime_two]
    have vp (i) : x.factorization (p i) = 1 := by
      have nd : ¬p i ∣ Q := avoid (hp i) hq univ (fun j _ => (sep i j).ne)
      unfold x
      rw [Nat.factorization_div d, Finsupp.tsub_apply,
        Nat.factorization_eq_zero_of_not_dvd nd, tsub_zero]
      exact val _ (hp i) (mp.monotone (Fin.zero_le i)) ((sep i 0).trans (qn 0))
    have wq (i) : x.factorization (q i) = 0 := by
      unfold x Q
      rw [Nat.factorization_div d, Finsupp.tsub_apply, vq, onProd hq mq, tsub_self]
    have sa : (sigma 1 (P*x) : ℝ) = P*A*sigma 1 x := by
      refine boost xp hp mp vp a ?_ univ
      intro i
      have hi := (hp i).pos
      unfold a
      simp only [sigma_apply_prime_pow (hp i)]
      norm_num [sum_range_succ]
      field_simp
      ring
    have sb : (sigma 1 L : ℝ) = Q*B*sigma 1 x := by
      rw [← eq]
      refine boost xp hq mq wq b ?_ univ
      intro i
      have hi := (hq i).pos
      unfold b
      simp only [sigma_apply_prime_pow (hq i)]
      norm_num [sum_range_succ]
      field_simp
      ring
    have sy := twoGain hn y v2
    rw [sa] at sy
    have sx : 0 < sigma 1 x := by
      rw [sigma_one_apply]
      exact sum_pos (fun i hi => Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hi).1 xp)
        ⟨1, Nat.one_mem_divisors.mpr xp.ne'⟩
    have hr : (Q:ℝ) < 4*P*((u:ℝ)+1) := by
      exact_mod_cast Nat.lt_mul_div_succ Q (show 0 < 4*P by positivity)
    change (1 + g/n) * (sigma 1 L : ℝ) < _
    rw [sb]
    exact lt_of_lt_of_le (compareGain ap cp (by positivity) (by positivity)
      (by positivity) h hr sy) (scale up z)

#print axioms deliver
