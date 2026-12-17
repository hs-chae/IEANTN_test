import Mathlib
open ArithmeticFunction
open scoped BigOperators

noncomputable def V (a : ℕ) : ℝ := sigma 1 a

lemma vp {a : ℕ} (ha : 0 < a) : 0 < V a := by
  unfold V
  exact_mod_cast sigma_pos 1 a ha.ne'

lemma vm {a b : ℕ} (h : Nat.Coprime a b) : V (a*b) = V a * V b := by
  unfold V
  rw [isMultiplicative_sigma.map_mul_of_coprime h]
  push_cast
  rfl

lemma localEq {a p e k : ℕ} (ha : 0 < a) (hp : Nat.Prime p)
    (he : a.factorization p = e) (c : ℝ)
    (hc : V (p^(k+e)) = c * V (p^e)) : V (p^k * a) = c * V a := by
  let b := a / p^e
  have hb : p.Coprime b := by
    apply hp.coprime_iff_not_dvd.mpr
    unfold b
    rw [← he]
    exact Nat.not_dvd_ordCompl hp ha.ne'
  have E : a = p^e*b := by
    unfold b
    rw [← he]
    exact (Nat.ordProj_mul_ordCompl_eq_self a p).symm
  rw [E, ← mul_assoc, ← pow_add, vm (hb.pow_left _), vm (hb.pow_left _), hc, mul_assoc]

lemma vpow {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    V (p^e) = ∑ i ∈ Finset.range (e+1), (p : ℝ)^i := by
  unfold V
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  rfl

lemma extra (b a : ℕ) : (b : ℝ) * V a ≤ V (b*a) := by
  induction b using Nat.recOnMul generalizing a with
  | zero => simp [V]
  | one => simp
  | mul b d ih jh =>
    rw [Nat.cast_mul, mul_assoc, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (jh a) (by positivity : (0:ℝ) ≤ b)).trans (ih _)
  | prime p hp =>
    by_cases h : a = 0
    · simp [h, V]
    let e := a.factorization p
    let b := a / p^e
    have hb : p.Coprime b := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp h)
    have E : a = p^e*b := (Nat.ordProj_mul_ordCompl_eq_self a p).symm
    rw [E, ← mul_assoc, ← pow_succ', vm (hb.pow_left _), vm (hb.pow_left _),
      ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by unfold V; positivity)
    rw [vpow hp, vpow hp, Finset.sum_range_succ' _ (e+1), Finset.mul_sum]
    simp [pow_succ']

lemma twoPow (e : ℕ) : V (2^e) = (2:ℝ)^(e+1)-1 := by
  rw [vpow Nat.prime_two]
  norm_num
  have h := geom_sum_mul (2:ℝ) (e+1)
  norm_num at h
  exact h

lemma gainAux {a e n : ℕ} (ha : 0 < a) (hn : 0 < n)
    (he : a.factorization 2 = e) (H : (2:ℝ)^e ≤ n) :
    4 * (1 + (3:ℝ)/(8*n)) * V a ≤ V (4*a) := by
  let b := a / 2^e
  have hb : Nat.Coprime 2 b := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    unfold b
    rw [← he]
    exact Nat.not_dvd_ordCompl Nat.prime_two ha.ne'
  have F : a = 2^e*b := by
    unfold b
    rw [← he]
    exact (Nat.ordProj_mul_ordCompl_eq_self a 2).symm
  rw [F, ← mul_assoc 4, show (4:ℕ) = 2^2 by decide, ← pow_add,
    vm (hb.pow_left e), vm (hb.pow_left (2+e)), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by unfold V; positivity)
  rw [twoPow, twoPow, pow_succ, pow_succ, pow_add]
  field_simp
  linarith

variable {r : Fin 3 → ℕ}

lemma avoid (hr : ∀ i, Nat.Prime (r i)) {s : ℕ} (hs : Nat.Prime s)
    {t : Finset (Fin 3)} (h : ∀ i ∈ t, s ≠ r i) : ¬ s ∣ ∏ i ∈ t, r i := by
  intro D
  obtain ⟨i,hi,d⟩ := (hs.prime.dvd_finsetProd_iff r).mp D
  exact h i hi ((Nat.prime_dvd_prime_iff_eq hs (hr i)).mp d)

lemma prodV (hr : ∀ i, Nat.Prime (r i)) (mr : StrictMono r)
    {a e : ℕ} (ha : 0 < a) (he : ∀ i, a.factorization (r i) = e)
    (f : Fin 3 → ℝ) (hf : ∀ i, V (r i^(1+e)) = r i * f i * V (r i^e))
    (t : Finset (Fin 3)) :
    V ((∏ i ∈ t, r i)*a) = (↑(∏ i ∈ t, r i : ℕ) : ℝ) * (∏ i ∈ t, f i) * V a := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hit ih =>
    have ht : 0 < ∏ j ∈ t, r j := Finset.prod_pos (fun j _ => (hr j).pos)
    have E : ((∏ j ∈ t, r j)*a).factorization (r i) = e := by
      rw [Nat.factorization_mul ht.ne' ha.ne', Finsupp.add_apply, he,
        Nat.factorization_eq_zero_of_not_dvd (avoid hr (hr i) (t := t)
          (fun j hj h => hit (mr.injective h ▸ hj))), zero_add]
    have L := localEq (Nat.mul_pos ht ha) (hr i) E _ (hf i)
    rw [pow_one] at L
    rw [Finset.prod_insert hit, Finset.prod_insert hit, mul_assoc, L, ih, Nat.cast_mul]
    ring

lemma prodFact (hr : ∀ i, Nat.Prime (r i)) (mr : StrictMono r) (i : Fin 3) :
    (∏ j, r j).factorization (r i) = 1 := by
  rw [Nat.factorization_prod_apply (fun j _ => (hr j).ne_zero),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i), (hr i).factorization_self]
  intro j _ h
  apply Nat.factorization_eq_zero_of_not_dvd
  rw [Nat.prime_dvd_prime_iff_eq (hr i) (hr j)]
  exact fun d => h (mr.injective d.symm)

lemma splitOff (hr : ∀ i, Nat.Prime (r i)) (mr : StrictMono r)
    {l : ℕ} (hl : 0 < l) (he : ∀ i, l.factorization (r i) = 1) :
    ∃ a : ℕ, l = (∏ i, r i)*a := by
  have ht : 0 < ∏ i, r i := Finset.prod_pos (fun i _ => (hr i).pos)
  apply (Nat.factorization_le_iff_dvd ht.ne' hl.ne').mp
  rw [Finsupp.le_def]
  intro s
  by_cases h : ∃ i, s = r i
  · obtain ⟨i,rfl⟩ := h
    rw [prodFact hr mr, he]
  by_cases hs : Nat.Prime s
  · rw [Nat.factorization_eq_zero_of_not_dvd (avoid hr hs (t := Finset.univ)
      (fun i _ d => h ⟨i,d⟩))]
    exact Nat.zero_le _
  rw [(Nat.factorization_eq_zero_iff _ _).mpr (.inl hs)]
  exact Nat.zero_le _

lemma base0 {p : ℕ} (hp : Nat.Prime p) :
    V (p^(1+0)) = p * (1 + (1:ℝ)/p) * V (p^0) := by
  rw [vpow hp, vpow hp]
  have := hp.pos
  norm_num [Finset.sum_range_succ]
  field_simp
  ring

lemma base1 {p : ℕ} (hp : Nat.Prime p) :
    V (p^(1+1)) = p * (1 + (1:ℝ)/(p*(p+1))) * V (p^1) := by
  rw [vpow hp, vpow hp]
  have := hp.pos
  norm_num [Finset.sum_range_succ]
  field_simp
  ring

lemma compareV {Q P b : ℕ} {A B C G x y z w u : ℝ}
    (hQ : 0 < Q) (hP : 0 < P) (hA : 0 < A) (hC : 0 < C) (hx : 0 < x)
    (H : G * B ≤ A*C*(1-4*P/Q))
    (hb : Q < 4*P*b + 4*P)
    (Y : y = Q*B*x) (Z : z = P*A*x) (W : 4*C*z ≤ w) (U : b*w ≤ u) :
    G*y < u := by
  have E : (1:ℝ) - 4*P/Q < 4*P*b/Q := by
    have T : (Q:ℝ) < 4*P*b + 4*P := by exact_mod_cast hb
    field_simp
    linarith
  have L := mul_lt_mul_of_pos_right
    (H.trans_lt (mul_lt_mul_of_pos_left E (mul_pos hA hC)))
    (by positivity : (0:ℝ) < Q*x)
  rw [Y]
  calc
    _ = G * B * (Q*x) := by ring
    _ < _ := L
    _ = (b:ℝ) * (4*C*z) := by rw [Z]; field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left W (Nat.cast_nonneg b)).trans U

lemma keep {a t s : ℕ} (ha : 0 < a) (ht : 0 < t) (h : ¬ s ∣ t) :
    (t*a).factorization s = a.factorization s := by
  rw [Nat.factorization_mul ht.ne' ha.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h, zero_add]

set_option maxHeartbeats 800000 in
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
  have hn' : 0 < n := hn
  have sep (i j : Fin 3) : p i < q j :=
    lt_of_le_of_lt (mp.monotone (show i ≤ 2 by omega))
      (h2.trans_le (mq.monotone (Fin.zero_le j)))
  have qn (i : Fin 3) : q i < n :=
    lt_of_le_of_lt (mq.monotone (show i ≤ 2 by omega)) h3
  have sq0 : n < p 0 ^ 2 := by
    have pp := (hp 0).pos
    exact_mod_cast (Real.sqrt_lt' (by positivity : 0 < (p 0 : ℝ))).mp h1
  have big (i : Fin 3) : 2 < p i := by
    have := mp.monotone (Fin.zero_le i)
    have := (hp 0).two_le
    have := sep 0 0
    have := qn 0
    by_contra! H
    have F : p 0 = 2 := by omega
    rw [F] at sq0
    omega
  have expL {r : ℕ} (hr : Nat.Prime r) (lo : p 0 ≤ r) (hi : r < n) :
      n.lcmUpto.factorization r = 1 := by
    rw [Nat.factorization_lcmUpto n hr, Nat.log_eq_one_iff, ← sq r]
    exact ⟨sq0.trans_le (Nat.pow_le_pow_left lo _), hr.one_lt, hi.le⟩
  have eqQ (i) := expL (hq i) (sep 0 i).le (qn i)
  have eqP (i) := expL (hp i) (mp.monotone (Fin.zero_le i)) ((sep i 0).trans (qn 0))
  let P := ∏ i, p i
  let Q := ∏ i, q i
  let b := Q / (4*P)
  have hP : 0 < P := Finset.prod_pos (fun i _ => (hp i).pos)
  have hQ : 0 < Q := Finset.prod_pos (fun i _ => (hq i).pos)
  have np : ¬2 ∣ P := avoid hp Nat.prime_two (fun i _ => (big i).ne)
  have nq : ¬2 ∣ Q := avoid hq Nat.prime_two (fun i _ => ((big 0).trans (sep 0 i)).ne)
  obtain ⟨a,E⟩ := splitOff hq mq (Nat.lcmUpto_pos n) eqQ
  change n.lcmUpto = Q*a at E
  have ha : 0 < a := by
    have := Nat.lcmUpto_pos n
    rw [E] at this
    exact Nat.pos_of_mul_pos_left this
  have aq (i) : a.factorization (q i) = 0 := by
    have H := eqQ i
    rw [E, Nat.factorization_mul hQ.ne' ha.ne', Finsupp.add_apply, prodFact hq mq] at H
    omega
  have ap (i) : a.factorization (p i) = 1 := by
    have H := eqP i
    have D : ¬p i ∣ Q := avoid hq (hp i) (fun j _ => (sep i j).ne)
    rwa [E, keep ha hQ D] at H
  have pa := Nat.mul_pos hP ha
  have e2 : (P*a).factorization 2 = Nat.log 2 n := by
    rw [keep ha hP np, ← Nat.factorization_lcmUpto n Nat.prime_two, E, keep ha hQ nq]
  let A := fun i => 1 + (1:ℝ)/(p i*(p i+1))
  let B := fun i => 1 + (1:ℝ)/q i
  have Y := prodV hq mq ha aq B (fun i => base0 (hq i)) Finset.univ
  have Z := prodV hp mp ha ap A (fun i => base1 (hp i)) Finset.univ
  have W := gainAux pa hn' e2 (by exact_mod_cast Nat.pow_log_le_self 2 hn'.ne')
  have R : Q < 4*P*b + 4*P := by
    have H := Nat.mod_lt Q (by positivity : 0 < 4*P)
    have F := Nat.div_add_mod Q (4*P)
    unfold b
    omega
  let m := b*(4*(P*a))
  have win : (1+g/n)*V n.lcmUpto < V m := by
    rw [E]
    rw [← Nat.cast_prod, ← Nat.cast_prod] at h
    exact compareV hQ hP (Finset.prod_pos (fun i _ => by positivity))
      (by positivity) (vp ha) h R Y Z W (extra b (4*(P*a)))
  have hm : 0 < m := by
    by_contra! H
    have L := vp (Nat.lcmUpto_pos n)
    have T : 0 < V m := lt_trans (by positivity) win
    rw [Nat.eq_zero_of_le_zero H] at T
    simp [V] at T
  have hb : 0 < b := Nat.pos_of_mul_pos_right hm
  refine ⟨m, hm, ?_, ?_, win⟩
  · have lt : 4*P*b < Q := Nat.mul_div_lt_iff_not_dvd.mpr
      (fun D => nq (dvd_trans (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) P) D))
    rw [E, show m = 4*P*b*a by unfold m; ring]
    exact Nat.mul_lt_mul_of_pos_right lt ha
  intro s hs
  obtain ⟨pr,ne,dP,dQ,db⟩ := fixed s hs
  have d4 : ¬s ∣ 4 := by
    change ¬s ∣ 2^2
    exact fun d => ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  unfold m
  rw [E, keep (Nat.mul_pos (by decide : 0 < 4) pa) hb db,
      keep pa (by decide : 0 < 4) d4, keep ha hP dP, keep ha hQ dQ]

#print axioms deliver
