import Mathlib
open ArithmeticFunction
open scoped BigOperators
set_option maxHeartbeats 1000000

noncomputable def D (x : ℕ) : ℝ := sigma 1 x

lemma dm {x y : ℕ} (h : x.Coprime y) : D (x*y) = D x * D y := by
  unfold D
  rw [isMultiplicative_sigma.map_mul_of_coprime h, Nat.cast_mul]

lemma dp {p : ℕ} (hp : p.Prime) (k : ℕ) :
    D (p^k) = ∑ j ∈ Finset.range (k+1), (p : ℝ)^j := by
  simp [D, sigma_apply_prime_pow hp]

lemma dpos {x : ℕ} (hx : 0 < x) : 0 < D x := by
  unfold D
  rw [sigma_apply]
  exact_mod_cast Finset.sum_pos (fun i hi => pow_pos (Nat.pos_of_mem_divisors hi) 1)
    ⟨x, Nat.mem_divisors.mpr ⟨dvd_refl _, hx.ne'⟩⟩

lemma scaleD {x t : ℕ} (ht : 0 < t) : (t:ℝ)*D x ≤ D (t*x) := by
  unfold D
  simp only [sigma_apply, pow_one]
  norm_cast
  rw [Finset.mul_sum, ← Finset.sum_image (f := fun i : ℕ => i) (g := fun i : ℕ => t*i)
    (s := x.divisors) (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left ht e)]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (by intros; omega)
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hd,hx⟩ := Nat.mem_divisors.mp hj
  exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ hd, mul_ne_zero ht.ne' hx⟩

lemma splitD {x p : ℕ} (hx : 0 < x) (hp : p.Prime) (h : x.factorization p = 1) :
    ∃ y, 0 < y ∧ x = p*y ∧ D x = (p+1:ℝ)*D y ∧
      D (p*x) = ((p:ℝ)^2+p+1)*D y := by
  have e := Nat.ordProj_mul_ordCompl_eq_self x p
  have c := Nat.coprime_ordCompl hp hx.ne'
  rw [h, pow_one] at e c
  refine ⟨x/p, Nat.pos_of_ne_zero (by intro z; rw [z,mul_zero] at e; omega), e.symm, ?_, ?_⟩
  · conv => lhs; rw [← e, dm c]
    have a := dp hp 1
    rw [pow_one] at a
    rw [a]
    simp [Finset.sum_range_succ, add_comm]
  · conv => lhs; rw [← e, ← mul_assoc, ← sq, dm (c.pow_left 2), dp hp]
    simp only [pow_zero, pow_one, Finset.sum_range_zero, zero_add, Finset.sum_range_succ]
    ring

lemma valOther {p x y s : ℕ} (hp : p.Prime) (hy : 0 < y)
    (e : x = p*y) (ne : s ≠ p) : x.factorization s = y.factorization s := by
  simp [e, Nat.factorization_mul hp.ne_zero hy.ne', hp.factorization, ne.symm]

noncomputable def A (p : ℕ) : ℝ := 1 + 1 / ((p:ℝ)*(p+1))
noncomputable def B (p : ℕ) : ℝ := 1 + 1 / (p:ℝ)

lemma peel (p : Fin 3 → ℕ) (hp : ∀ i, (p i).Prime) (mp : StrictMono p)
    (u : Finset (Fin 3)) (x : ℕ) (hx : 0 < x)
    (hv : ∀ i ∈ u, x.factorization (p i) = 1) :
    ∃ y : ℕ, 0 < y ∧ x = (∏ i ∈ u, p i)*y ∧
      D x = (∏ i ∈ u, (p i:ℝ)) * (∏ i ∈ u, B (p i)) * D y ∧
      (∀ s, (∀ i ∈ u, s ≠ p i) → x.factorization s = y.factorization s) := by
  induction u using Finset.induction_on generalizing x with
  | empty => exact ⟨x,hx,by simp⟩
  | @insert a u ha ih =>
    obtain ⟨z,hz,e,d,_⟩ := splitD hx (hp a) (hv a (by simp))
    obtain ⟨y,hy,f,r,w⟩ := ih z hz (by
      intro i hi
      rw [← valOther (hp a) hz e (show p i ≠ p a from
        fun h => ha (mp.injective h ▸ hi))]
      exact hv i (by simp [hi]))
    refine ⟨y,hy,?_,?_,?_⟩
    · rw [Finset.prod_insert ha, e, f, mul_assoc]
    · have l : (p a:ℝ)+1 = p a * B (p a) := by
        have h : (p a:ℝ) ≠ 0 := by exact_mod_cast (hp a).ne_zero
        unfold B
        field_simp
      rw [d, r, l, Finset.prod_insert ha, Finset.prod_insert ha]
      ring
    · intro s hs
      rw [valOther (hp a) hz e (hs a (by simp)), w s (fun i hi => hs i (by simp [hi]))]

lemma raiseD (p : Fin 3 → ℕ) (hp : ∀ i, (p i).Prime) (mp : StrictMono p)
    (u : Finset (Fin 3)) (x : ℕ) (hx : 0 < x)
    (hv : ∀ i ∈ u, x.factorization (p i) = 1) :
    D ((∏ i ∈ u, p i)*x) = (∏ i ∈ u, (p i:ℝ)) * (∏ i ∈ u, A (p i)) * D x := by
  induction u using Finset.induction_on generalizing x with
  | empty => simp
  | @insert a u ha ih =>
    have hz := Nat.mul_pos (hp a).pos hx
    obtain ⟨y,hy,e,d,r⟩ := splitD hx (hp a) (hv a (by simp))
    have l : (p a:ℝ)^2+p a+1 = p a * A (p a) * (p a + 1) := by
      have h : (0:ℝ) < p a := by exact_mod_cast (hp a).pos
      unfold A
      field_simp
    rw [Finset.prod_insert ha, mul_comm (p a), mul_assoc, ih _ hz (by
      intro i hi
      rw [valOther (hp a) hx rfl (show p i ≠ p a from
        fun h => ha (mp.injective h ▸ hi))]
      exact hv i (by simp [hi])), r, d, l, Finset.prod_insert ha, Finset.prod_insert ha]
    ring

lemma twoD (k : ℕ) : D (2^k) = 2*(2:ℝ)^k-1 := by
  rw [dp Nat.prime_two]
  have h := geom_sum_mul (2:ℝ) (k+1)
  norm_num [pow_succ] at *
  linarith

lemma boost {x n : ℕ} (hx : 0 < x) (hn : 0 < n)
    (hv : x.factorization 2 = Nat.log 2 n) :
    4 * (1 + (3:ℝ)/(8*n)) * D x ≤ D (4*x) := by
  let k := x.factorization 2
  let y := x / 2^k
  have c : Nat.Coprime 2 y := Nat.coprime_ordCompl Nat.prime_two hx.ne'
  have e : 2^k*y = x := Nat.ordProj_mul_ordCompl_eq_self x 2
  have hy : 0 < y := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at e; omega)
  have f : 4*x = 2^(k+2)*y := by rw [pow_add, mul_comm (2^k), mul_assoc, e]; rfl
  have d : D x = (2*(2:ℝ)^k-1)*D y := by
    conv => lhs; rw [← e, dm (c.pow_left _), twoD]
  rw [f, dm (c.pow_left _), twoD, d, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (dpos hy).le
  have h : (2:ℝ)^k ≤ n := by
    exact_mod_cast (show 2^k ≤ n by unfold k; rw [hv]; exact Nat.pow_log_le_self _ hn.ne')
  rw [pow_add]
  field_simp
  linarith

lemma finishD {P Q t n a b g L X : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hn : 0 < n)
    (ha : 0 < a) (hx : 0 < X)
    (h : (1+g/n)*b ≤ a*(1+3/(8*n))*(1-4*P/Q))
    (ht : Q < 4*P*t + 4*P)
    (e : L = Q*b*X) :
    (1+g/n)*L < t*(P*a*(4*(1+3/(8*n))*X)) := by
  have f : 1-4*P/Q < 4*P*t/Q := by
    field_simp
    linarith
  have v := h.trans_lt (mul_lt_mul_of_pos_left f (by positivity))
  rw [e]
  calc
    _ = (1+g/n)*b*(Q*X) := by ring
    _ < a*(1+3/(8*n))*(4*P*t/Q)*(Q*X) :=
      mul_lt_mul_of_pos_right v (by positivity)
    _ = _ := by field_simp

lemma val4 {x s : ℕ} (hx : 0 < x) (hs : s ≠ 2) :
    (4*x).factorization s = x.factorization s := by
  rw [show 4*x = 2*(2*x) by ring, valOther Nat.prime_two (show 0 < 2*x by omega) rfl hs,
    valOther Nat.prime_two hx rfl hs]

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
  have pi (i : Fin 3) : p 0 ≤ p i := mp.monotone (Fin.zero_le i)
  have pq (i j : Fin 3) : p i < q j :=
    lt_of_le_of_lt (mp.monotone (show i ≤ 2 by omega))
      (h2.trans_le (mq.monotone (Fin.zero_le j)))
  have qn (j : Fin 3) : q j < n :=
    lt_of_le_of_lt (mq.monotone (show j ≤ 2 by omega)) h3
  have ns : n < p 0 * p 0 := by
    rw [Real.sqrt_lt (by positivity) (by positivity), sq] at h1
    exact_mod_cast h1
  have p2 (i : Fin 3) : 2 < p i := by
    have := (hp 0).two_le
    have := mp (show 0 < (2 : Fin 3) by decide)
    have := pi i
    by_contra! hh
    rw [show p 0 = 2 by omega] at ns
    have := qn 0
    omega
  have q2 (i : Fin 3) : 2 < q i := (p2 0).trans (pq 0 i)
  have val (r : ℕ) (hr : r.Prime) (lo : p 0 ≤ r) (hi : r < n) :
      n.lcmUpto.factorization r = 1 := by
    rw [Nat.factorization_lcmUpto n hr, Nat.log_eq_one_iff]
    exact ⟨ns.trans_le (Nat.mul_le_mul lo lo), hr.one_lt, hi.le⟩
  obtain ⟨x,hx,e,d,w⟩ := peel q hq mq Finset.univ _ (Nat.lcmUpto_pos n)
    (fun i _ => val _ (hq i) (pq 0 i).le (qn i))
  have v2 : x.factorization 2 = Nat.log 2 n := by
    rw [← w 2 (fun i _ => (q2 i).ne), Nat.factorization_lcmUpto n Nat.prime_two]
  have vp : ∀ i ∈ Finset.univ, (4*x).factorization (p i) = 1 := by
    intro i _
    rw [val4 hx (p2 i).ne', ← w _ (fun j _ => (pq i j).ne)]
    exact val _ (hp i) (pi i) ((pq i 0).trans (qn 0))
  let P := ∏ i, p i
  let Q := ∏ i, q i
  let t := Q / (4*P)
  have hP : 0 < P := Finset.prod_pos (fun i _ => (hp i).pos)
  have hQ : 0 < Q := Finset.prod_pos (fun i _ => (hq i).pos)
  have h4 : 0 < 4*P := by omega
  have ht : Q < 4*P*t + 4*P := by
    have := Nat.div_add_mod Q (4*P)
    have := Nat.mod_lt Q h4
    unfold t
    omega
  have hlt : 4*P*t < Q := by
    apply lt_of_le_of_ne (Nat.mul_div_le Q (4*P))
    intro he
    have nd (i : Fin 3) : ¬2 ∣ q i := by
      rw [(hq i).dvd_iff_eq (by decide : 2 ≠ 1)]
      exact (q2 i).ne'
    have odd : ¬2 ∣ Q := by
      unfold Q
      rw [Fin.prod_univ_three]
      exact Nat.prime_two.not_dvd_mul (Nat.prime_two.not_dvd_mul (nd _) (nd _)) (nd _)
    apply odd
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _) _
  have hPr : (0:ℝ) < P := by exact_mod_cast hP
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  have ha : 0 < ∏ i, A (p i) := Finset.prod_pos (fun i _ => by unfold A; positivity)
  have cp : (P:ℝ) = ∏ i, (p i:ℝ) := Nat.cast_prod _ _
  have cq : (Q:ℝ) = ∏ i, (q i:ℝ) := Nat.cast_prod _ _
  rw [← cp, ← cq] at h
  rw [← cq] at d
  have main := finishD hPr hQr (show (0:ℝ) < n by positivity) ha (dpos hx) h
    (show (Q:ℝ) < 4*P*t + 4*P by exact_mod_cast ht) d
  have ht0 : 0 < t := by
    by_contra! ht'
    rw [show t = 0 from Nat.eq_zero_of_le_zero ht', Nat.cast_zero, zero_mul] at main
    have := dpos (Nat.lcmUpto_pos n)
    exact (not_lt_of_ge (by positivity)) main
  refine ⟨t*(P*(4*x)), by positivity, ?_, ?_, ?_⟩
  · rw [e]
    change _ < Q*x
    convert Nat.mul_lt_mul_of_pos_right hlt hx using 1
    ring
  · intro s hs
    obtain ⟨_,ne,np,nq,nt⟩ := fixed s hs
    have ws := w s (fun i hi hsi => nq (hsi.symm ▸ Finset.dvd_prod_of_mem q hi))
    rw [ws, Nat.factorization_mul ht0.ne' (by positivity),
      Nat.factorization_mul hP.ne' (by positivity), Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (show ¬s ∣ t from nt),
      Nat.factorization_eq_zero_of_not_dvd (show ¬s ∣ P from np), val4 hx ne, zero_add, zero_add]
  · apply lt_of_lt_of_le main
    apply le_trans _ (scaleD ht0)
    have r := raiseD p hp mp Finset.univ _ (by positivity : 0 < 4*x) vp
    rw [← cp] at r
    change _ ≤ (t:ℝ)*D ((∏ i, p i)*(4*x))
    rw [r]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (boost hx hn v2) (mul_pos hPr ha).le) (by positivity)

#print axioms deliver
