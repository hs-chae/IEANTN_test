import Mathlib
open ArithmeticFunction
noncomputable section

-- Normalize sigma so that introducing any extra factor is harmless.
def F (x : ℕ) : ℝ := (sigma 1 x : ℝ) / x
def G (p a : ℕ) : ℝ := ∑ i ∈ Finset.range (a+1), (p : ℝ)^i

lemma gp (p a : ℕ) : 0 < G p a := by
  unfold G
  rw [geom_sum_succ]
  positivity

lemma fp {x : ℕ} (hx : 0 < x) : 0 < F x := by
  have hs : 0 < sigma 1 x := by
    rw [sigma_apply]
    exact Finset.sum_pos (fun i hi => pow_pos (Nat.pos_of_mem_divisors hi) _)
      ⟨x, Nat.mem_divisors.mpr ⟨dvd_refl _, hx.ne'⟩⟩
  unfold F
  positivity

-- Split off the entire p-part of x, then adjust only that part.
lemma fStep {p x : ℕ} (hp : Nat.Prime p) (hx : 0 < x) (k : ℕ) :
    F (x * p^k) = F x * (G p (x.factorization p + k) /
      ((p:ℝ)^k * G p (x.factorization p))) := by
  let a := x.factorization p
  let y := x / p^a
  have he : p^a * y = x := Nat.ordProj_mul_ordCompl_eq_self x p
  have hc : p.Coprime y := Nat.coprime_ordCompl hp hx.ne'
  have aux (b : ℕ) : F (p^b * y) = G p b / (p:ℝ)^b * F y := by
    unfold F G
    rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left b), sigma_apply_prime_pow hp]
    simp only [mul_one, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow]
    ring
  have h0 : F x = G p a / (p:ℝ)^a * F y := he ▸ aux a
  have he' : x * p^k = p^(a+k) * y := by rw [pow_add, mul_right_comm, he]
  change _ = F x * (G p (a+k) / ((p:ℝ)^k * G p a))
  rw [he', aux, h0, pow_add]
  have := gp p a
  have := hp.pos
  field_simp

lemma fOne {p x : ℕ} (hp : Nat.Prime p) (hx : 0 < x) :
    F (x*p) = F x * (1 + 1 / ((p:ℝ) * G p (x.factorization p))) := by
  have h := fStep hp hx 1
  rw [pow_one, pow_one] at h
  rw [h]
  have he (a : ℕ) : G p (a+1) = p * G p a + 1 := by
    unfold G
    rw [geom_sum_succ]
  rw [he]
  have := gp p (x.factorization p)
  have := hp.pos
  field_simp

lemma fMono {x : ℕ} (hx : 0 < x) (t : ℕ) (ht : 0 < t) : F x ≤ F (x*t) := by
  induction t using Nat.recOnMul generalizing x with
  | zero => omega
  | one => simp
  | prime p hp =>
    rw [fOne hp hx, mul_add, mul_one]
    have := fp hx
    have := gp p (x.factorization p)
    exact le_add_of_nonneg_right (by positivity)
  | mul a b ha hb =>
    rw [← mul_assoc]
    have hab := Nat.pos_of_mul_pos_left ht
    have haa := Nat.pos_of_mul_pos_right ht
    exact (ha hx haa).trans (hb (Nat.mul_pos hx haa) hab)

-- Two extra powers of two: G(a+2) = 4 G(a) + 3.
lemma fFour {x n : ℕ} (hx : 0 < x) (hn : 0 < n)
    (he : x.factorization 2 = Nat.log 2 n) :
    F x * (1 + 3 / (8 * (n:ℝ))) ≤ F (x*4) := by
  have h := fStep Nat.prime_two hx 2
  rw [he] at h
  norm_num at h
  rw [h]
  apply mul_le_mul_of_nonneg_left _ (fp hx).le
  let a := Nat.log 2 n
  have hh : G 2 (a+2) = 4 * G 2 a + 3 := by
    unfold G
    rw [geom_sum_succ, geom_sum_succ]
    norm_num
    ring
  rw [hh]
  have hle : G 2 a ≤ 2 * (n:ℝ) := by
    have ht : (2:ℝ)^a ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
    have e := geom_sum_mul (2:ℝ) (a+1)
    rw [pow_succ] at e
    unfold G
    push_cast
    linarith
  have := gp 2 a
  change _ ≤ (4 * G 2 a + 3) / (4 * G 2 a)
  field_simp
  linarith

lemma vm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (r : ℕ) :
    (a*b).factorization r = a.factorization r + b.factorization r := by
  rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply]

lemma vc {a b r : ℕ} (ha : 0 < a) (hb : 0 < b) (hr : Nat.Prime r)
    (h : r.Coprime b) : (a*b).factorization r = a.factorization r := by
  rw [vm ha hb, Nat.factorization_eq_zero_of_not_dvd (hr.coprime_iff_not_dvd.mp h),
    add_zero]

variable {u : Fin 3 → ℕ}
lemma prodP (hu : ∀ i, Nat.Prime (u i)) (t : Finset (Fin 3)) :
    0 < ∏ i ∈ t, u i := Finset.prod_pos (fun i _ => (hu i).pos)

lemma apart (hu : ∀ i, Nat.Prime (u i)) (mu : StrictMono u)
    {t : Finset (Fin 3)} {i : Fin 3} (hi : i ∉ t) :
    (u i).Coprime (∏ j ∈ t, u j) :=
  Nat.Coprime.prod_right fun j hj => (Nat.coprime_primes (hu i) (hu j)).mpr
    (mu.injective.ne (by exact fun e => hi (e ▸ hj)))

lemma vd (hu : ∀ i, Nat.Prime (u i)) (mu : StrictMono u)
    {t : Finset (Fin 3)} {i : Fin 3} (hi : i ∈ t) :
    (∏ j ∈ t, u j).factorization (u i) = 1 := by
  rw [← Finset.mul_prod_erase t u hi, vc (hu i).pos (prodP hu _) (hu i)
    (apart hu mu (Finset.notMem_erase _ _)), (hu i).factorization_self]

lemma fProd (hu : ∀ i, Nat.Prime (u i)) (mu : StrictMono u)
    {x : ℕ} (hx : 0 < x) (a : ℕ) (hv : ∀ i, x.factorization (u i) = a)
    (t : Finset (Fin 3)) :
    F (x * ∏ i ∈ t, u i) =
    F x * ∏ i ∈ t, (1 + 1 / ((u i:ℝ) * G (u i) a)) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_comm (u i), ← mul_assoc,
      fOne (hu i) (Nat.mul_pos hx (prodP hu _)),
      vc hx (prodP hu _) (hu i) (apart hu mu hi), hv, ih]
    ring

lemma vL {n r : ℕ} (hr : Nat.Prime r) (lo : Real.sqrt n < r) (hi : r ≤ n) :
    (Nat.lcmUpto n).factorization r = 1 := by
  rw [Nat.factorization_lcmUpto n hr]
  apply Nat.log_eq_of_pow_le_of_lt_pow (by simpa using hi)
  exact_mod_cast (Real.sqrt_lt' (by exact_mod_cast hr.pos)).mp lo

lemma combine {A C D E R B X Y Z W : ℝ}
    (h : A * C ≤ D * E * R) (hb : 0 < B) (hx : 0 < X)
    (hd : 0 < D) (he : 0 < E) (hy : 0 < Y)
    (hl : Z = B * C) (hm : B * D * E ≤ W) (hr : R * X < Y) :
    A * (Z * X) < W * Y := by
  calc
    _ = B * (A*C) * X := by rw [hl]; ring
    _ ≤ B * (D*E*R) * X := by gcongr
    _ = B * D * E * (R * X) := by ring
    _ < B * D * E * Y := by gcongr
    _ ≤ W * Y := by gcongr

-- The floor loses strictly less than one step of size 4BP.
lemma sizes {P Q B : ℕ} (hp : 0 < P) (hq : 0 < Q) (hb : 0 < B)
    (hr : 0 < 1 - 4 * (P:ℝ) / Q)
    (nd : ¬ (4*P) ∣ Q) :
    0 < Q / (4*P) ∧
    B*P*4*(Q/(4*P)) < B*Q ∧
    (1 - 4 * (P:ℝ) / Q) * (↑(B*Q) : ℝ) < ↑(B*P*4*(Q/(4*P))) := by
  have hl := (div_lt_iff₀ (show (0:ℝ) < Q by positivity)).mp
    (sub_pos.mp hr)
  rw [one_mul] at hl
  have hn : 4*P < Q := by exact_mod_cast hl
  refine ⟨Nat.div_pos hn.le (by positivity), ?_, ?_⟩
  · rw [show B*P*4*(Q/(4*P)) = B*(4*P*(Q/(4*P))) by ring]
    apply Nat.mul_lt_mul_of_pos_left _ hb
    exact lt_of_le_of_ne (Nat.mul_div_le _ _) (fun e => nd ⟨_, e.symm⟩)
  · have hu : (Q:ℝ) < 4 * (P:ℝ) * (↑(Q/(4*P)) + (1:ℝ)) := by
      exact_mod_cast Nat.lt_mul_div_succ Q (show 0 < 4*P by positivity)
    push_cast
    rw [show (1 - 4 * (P:ℝ) / Q) * (B*Q) = (B:ℝ) * (Q - 4*P) by field_simp]
    linarith only [mul_lt_mul_of_pos_left hu (show (0:ℝ) < B by positivity)]

lemma unF {x : ℕ} (hx : 0 < x) : (sigma 1 x : ℝ) = F x * x := by
  unfold F
  field_simp

open ArithmeticFunction
open scoped BigOperators
set_option maxHeartbeats 1600000 in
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
  have pq (i j : Fin 3) : p i < q j :=
    lt_of_le_of_lt (mp.monotone (show i ≤ 2 by omega))
      (h2.trans_le (mq.monotone (show 0 ≤ j by omega)))
  have qn (i : Fin 3) : q i < n :=
    lt_of_le_of_lt (mq.monotone (show i ≤ 2 by omega)) h3
  have pl (i : Fin 3) : Real.sqrt n < p i :=
    h1.trans_le (by exact_mod_cast mp.monotone (show 0 ≤ i by omega))
  have nl : 4 ≤ n := by
    have := (hp 0).two_le
    have := pq 0 0
    have := qn 0
    omega
  have pt (i : Fin 3) : 2 < p i := by
    have hh : n < (p i)^2 := by
      exact_mod_cast (Real.sqrt_lt' (by exact_mod_cast (hp i).pos)).mp (pl i)
    by_contra! he
    have : p i = 2 := le_antisymm he (hp i).two_le
    rw [this] at hh
    omega
  let P := ∏ i, p i
  let Q := ∏ i, q i
  let L := Nat.lcmUpto n
  have hP : 0 < P := prodP hp _
  have hQ : 0 < Q := prodP hq _
  have hL : 0 < L := Nat.lcmUpto_pos _
  have vq (i : Fin 3) : L.factorization (q i) = 1 :=
    vL (hq i) (h1.trans (by exact_mod_cast pq 0 i)) (qn i).le
  have hd : Q ∣ L := by
    unfold Q
    generalize (Finset.univ : Finset (Fin 3)) = t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi]
      exact (apart hq mq hi).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_factorization_pos (by rw [vq]; decide)) ih
  obtain ⟨B, hB⟩ := hd
  rw [mul_comm] at hB
  have hb : 0 < B := Nat.pos_of_mul_pos_right (hB ▸ hL : 0 < B*Q)
  have cq (r : ℕ) (hr : Nat.Prime r) (hl : ∀ i, r < q i) : r.Coprime Q :=
    Nat.Coprime.prod_right fun i _ => (Nat.coprime_primes hr (hq i)).mpr (hl i).ne
  have nd : ¬4 * P ∣ Q := by
    intro e
    have ht := cq 2 Nat.prime_two (fun i => (pt 0).trans (pq 0 i))
    exact Nat.prime_two.coprime_iff_not_dvd.mp ht
      (dvd_trans (show 2 ∣ 4 by decide) (dvd_trans (dvd_mul_right _ _) e))
  have hzero (i : Fin 3) : B.factorization (q i) = 0 := by
    have e := vq i
    rw [hB, vm hb hQ, show Q.factorization (q i) = 1 from
      vd hq mq (Finset.mem_univ _)] at e
    omega
  have hone (i : Fin 3) : B.factorization (p i) = 1 := by
    rw [← vc hb hQ (hp i) (cq _ (hp i) (pq i)), ← hB]
    exact vL (hp i) (pl i) ((pq i 0).trans (qn 0)).le
  have htwo : (B*P).factorization 2 = Nat.log 2 n := by
    have cp : Nat.Coprime 2 P := Nat.Coprime.prod_right fun i _ =>
      (Nat.coprime_primes Nat.prime_two (hp i)).mpr (pt i).ne
    rw [vc hb hP Nat.prime_two cp, ← vc hb hQ Nat.prime_two
      (cq _ Nat.prime_two (fun i => (pt 0).trans (pq 0 i))), ← hB]
    exact Nat.factorization_lcmUpto _ Nat.prime_two
  let C := ∏ i, (1 + (1:ℝ) / q i)
  let D := ∏ i, (1 + (1:ℝ) / (p i * (p i + 1)))
  have hc : 0 < C := Finset.prod_pos fun i _ => by positivity
  have hd' : 0 < D := Finset.prod_pos fun i _ => by positivity
  have he : 0 < 1 + (3:ℝ) / (8*n) := by positivity
  rw [← Nat.cast_prod, ← Nat.cast_prod] at h
  have hr : 0 < 1 - 4*(P:ℝ)/Q :=
    pos_of_mul_pos_right (lt_of_lt_of_le
      (mul_pos (show 0 < 1 + g / n by positivity) hc) h) (mul_pos hd' he).le
  obtain ⟨ht, hlt, hratio⟩ := sizes hP hQ hb hr nd
  let t := Q / (4*P)
  let m := B*P*4*t
  have hbP := Nat.mul_pos hb hP
  have hb4 := Nat.mul_pos hbP (show 0 < 4 by decide)
  have hm : 0 < m := Nat.mul_pos hb4 ht
  refine ⟨m, hm, hlt.trans_eq hB.symm, ?_, ?_⟩
  · intro s hs
    obtain ⟨sp, sn, sP, sQ, st⟩ := fixed s hs
    have s4 : s.Coprime 4 := by
      exact ((Nat.coprime_primes sp Nat.prime_two).mpr sn).pow_right 2
    change (B*P*4*t).factorization s = L.factorization s
    rw [vc hb4 ht sp (sp.coprime_iff_not_dvd.mpr st), vc hbP (by decide) sp s4,
      vc hb hP sp (sp.coprime_iff_not_dvd.mpr sP), hB,
      vc hb hQ sp (sp.coprime_iff_not_dvd.mpr sQ)]
  · have hC : F L = F B * C := by
      rw [hB]
      simpa [Q, C, G] using fProd hq mq hb 0 hzero Finset.univ
    have hD : F (B*P) = F B * D := by
      have e (r : ℕ) : G r 1 = (r:ℝ) + 1 := by
        unfold G
        rw [geom_sum_succ]
        simp
      simpa only [P, D, e] using fProd hp mp hb 1 hone Finset.univ
    have hW : F B * D * (1 + 3 / (8 * (n:ℝ))) ≤ F m := by
      rw [← hD]
      exact (fFour hbP hn htwo).trans (fMono hb4 t ht)
    change _ * (sigma 1 L : ℝ) < _
    rw [unF hL, unF hm]
    apply combine h (fp hb) (by exact_mod_cast hL) hd' he (by exact_mod_cast hm) hC hW
    rw [hB]
    exact hratio

#print axioms deliver
