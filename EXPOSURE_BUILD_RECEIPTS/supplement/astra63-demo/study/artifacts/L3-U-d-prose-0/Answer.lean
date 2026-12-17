import Mathlib
open ArithmeticFunction
open scoped BigOperators
noncomputable section

def H (x : ℕ) : ℝ := (sigma 1 x : ℝ) / x

lemma Hpos {x : ℕ} (hx : 0 < x) : 0 < H x :=
  div_pos (by exact_mod_cast sigma_pos 1 x hx.ne') (by positivity)

lemma Hmul {x y : ℕ} (h : x.Coprime y) : H (x*y) = H x * H y := by
  unfold H
  rw [isMultiplicative_sigma.map_mul_of_coprime h]
  push_cast
  ring

lemma Hsum {x : ℕ} (hx : 0 < x) :
    H x = ∑ d ∈ x.divisors, (1 : ℝ) / d := by
  unfold H
  rw [sigma_eq_sum_div]
  simp only [pow_one, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have := Nat.pos_of_mem_divisors hd
  rw [Nat.cast_div (Nat.mem_divisors.mp hd).1 (by positivity)]
  field_simp

lemma Hmono {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (d : x ∣ y) : H x ≤ H y := by
  rw [Hsum hx, Hsum hy]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Nat.divisors_subset_of_dvd hy.ne' d)
    (by intros; positivity)

def A (p : ℕ) : ℝ := 1 + (1 : ℝ) / (p * (p + 1))
def B (p : ℕ) : ℝ := 1 + (1 : ℝ) / p

lemma Hp {p : ℕ} (hp : p.Prime) : H p = B p := by
  unfold H B
  have e := sigma_one_apply_prime_pow (i := 1) hp
  norm_num [Finset.sum_range_succ] at e
  rw [e]
  push_cast
  have := hp.pos
  field_simp
  ring

lemma Hp2 {p : ℕ} (hp : p.Prime) : H (p^2) = A p * H p := by
  rw [Hp hp]
  unfold H A B
  rw [sigma_one_apply_prime_pow hp]
  norm_num [Finset.sum_range_succ]
  have := hp.pos
  field_simp
  ring

-- Remove each prime once, or multiply by each prime once.
lemma splitH (f : Fin 3 → ℕ) (hf : ∀ i, Nat.Prime (f i)) (inj : Function.Injective f)
    (t : Finset (Fin 3)) (x : ℕ) (hx : 0 < x)
    (v : ∀ i ∈ t, x.factorization (f i) = 1) :
    (∃ r : ℕ, x = (∏ i ∈ t, f i) * r ∧ H x = (∏ i ∈ t, B (f i)) * H r) ∧
    H ((∏ i ∈ t, f i)*x) = (∏ i ∈ t, A (f i)) * H x := by
  induction t using Finset.induction_on generalizing x with
  | empty => exact ⟨⟨x, by simp, by simp⟩, by simp⟩
  | @insert i t hi ih =>
    have vi := v i (by simp)
    obtain ⟨y, e⟩ := ((hf i).dvd_iff_one_le_factorization hx.ne').mpr vi.ge
    subst x
    have hy : 0 < y := Nat.pos_of_mul_pos_left hx
    have fac := Nat.factorization_mul (hf i).ne_zero hy.ne'
    have cy : (f i).Coprime y := by
      rw [(hf i).coprime_iff_not_dvd, (hf i).dvd_iff_one_le_factorization hy.ne']
      rw [fac, Finsupp.add_apply, (hf i).factorization_self] at vi
      omega
    have ct : ∀ j ∈ t, (f i).Coprime (f j) := by
      intro j hj
      exact (Nat.coprime_primes (hf i) (hf j)).mpr (fun e => hi (inj e ▸ hj))
    obtain ⟨⟨r, er, hr⟩, ha⟩ := ih y hy (by
      intro j hj
      have w := v j (by simp [hj])
      rwa [fac, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd
        ((hf j).coprime_iff_not_dvd.mp (ct j hj).symm), zero_add] at w)
    simp only [Finset.prod_insert hi]
    constructor
    · refine ⟨r, by rw [er, mul_assoc], ?_⟩
      rw [Hmul cy, Hp (hf i), hr, mul_assoc]
    · rw [show f i * (∏ j ∈ t, f j) * (f i * y) =
          f i ^ 2 * ((∏ j ∈ t, f j)*y) by ring,
        Hmul (((Nat.Coprime.prod_right ct).mul_right cy).pow_left 2),
        Hp2 (hf i), ha, Hmul cy]
      ring

lemma HtwoPow (k : ℕ) : H (2^k) = (2 * (2:ℝ)^k - 1) / (2:ℝ)^k := by
  unfold H
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  push_cast
  congr 1
  have h := geom_sum_mul_add (1:ℝ) (k+1)
  norm_num [pow_succ] at h
  linarith

lemma Hfour {x n : ℕ} (hx : 0 < x) (hn : 0 < n)
    (v : x.factorization 2 = Nat.log 2 n) :
    (1 + (3:ℝ)/(8*n)) * H x ≤ H (4*x) := by
  let k := Nat.log 2 n
  let r := x / 2^k
  have e : 2^k * r = x := by
    unfold r k
    rw [← v]
    exact Nat.ordProj_mul_ordCompl_eq_self x 2
  have hr : 0 < r := Nat.pos_of_mul_pos_left (e.symm ▸ hx : 0 < 2^k * r)
  have c : Nat.Coprime 2 r := by
    unfold r k
    rw [← v]
    exact Nat.coprime_ordCompl Nat.prime_two hx.ne'
  have bound : (2:ℝ)^k ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  rw [← e, show 4 * (2^k*r) = 2^(k+2)*r by ring, Hmul (c.pow_left k),
    Hmul (c.pow_left (k+2)), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Hpos hr).le
  rw [HtwoPow, HtwoPow, pow_add]
  have tp : 0 < (2:ℝ)^k := by positivity
  generalize (2:ℝ)^k = t at tp bound ⊢
  field_simp
  linarith

lemma bigVal {n p : ℕ} (hp : Nat.Prime p) (a : Real.sqrt n < p) (b : p < n) :
    n.lcmUpto.factorization p = 1 := by
  rw [Nat.factorization_lcmUpto n hp, Nat.log_eq_one_iff]
  refine ⟨?_, hp.one_lt, b.le⟩
  rw [← sq]
  have := hp.pos
  exact_mod_cast (Real.sqrt_lt' (by positivity : (0:ℝ) < p)).mp a

lemma keepVal {s a x : ℕ} (ha : 0 < a) (hx : 0 < x) (hs : ¬s ∣ a) :
    (a*x).factorization s = x.factorization s := by
  rw [Nat.factorization_mul ha.ne' hx.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hs, zero_add]

lemma recover {x : ℕ} (hx : 0 < x) : (sigma 1 x : ℝ) = H x * x := by
  unfold H
  rw [div_mul_cancel₀ _ (by positivity)]

-- Convert the strict floor estimate into a strict divisor-sum gain.
lemma finishGain {D Q W r L m : ℕ} {G F T : ℝ}
    (q : 0 < Q) (rr : 0 < r) (l : 0 < L) (mm : 0 < m)
    (t : 0 < T) (size : Q < D + W)
    (el : L = Q*r) (em : m = W*r)
    (h : G * F ≤ T * (1 - D / (Q:ℝ)))
    (hl : H L = F * H r) (hm : T * H r ≤ H m) :
    G * (sigma 1 L : ℝ) < (sigma 1 m : ℝ) := by
  have b : (1 - D / (Q:ℝ)) * L < m := by
    rw [el, em, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
    have a : (Q:ℝ) < D + (W:ℝ) := by exact_mod_cast size
    linarith
  rw [recover l, recover mm, hl]
  calc
    _ = G * F * (H r * L) := by ring
    _ ≤ T * (1 - D / (Q:ℝ)) * (H r * L) :=
      mul_le_mul_of_nonneg_right h (mul_nonneg (Hpos rr).le (by positivity))
    _ = T * H r * ((1 - D / (Q:ℝ)) * L) := by ring
    _ < T * H r * m := mul_lt_mul_of_pos_left b (mul_pos t (Hpos rr))
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (by positivity)

set_option maxHeartbeats 1500000 in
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
  let D := 4 * P
  let u := Q / D
  let W := D * u
  let F := ∏ i, B (q i)
  let E := ∏ i, A (p i)
  let T := E * (1 + (3:ℝ)/(8*n))
  have pp : 0 < P := Finset.prod_pos fun i _ => (hp i).pos
  have qq : 0 < Q := Finset.prod_pos fun i _ => (hq i).pos
  have dd : 0 < D := by unfold D; positivity
  have ll : 0 < L := Nat.lcmUpto_pos n
  have ff : 0 < F := Finset.prod_pos fun i _ => by unfold B; positivity
  have ee : 0 < E := Finset.prod_pos fun i _ => by unfold A; positivity
  have tt : 0 < T := by unfold T; positivity
  have gain : (1 + g / n) * F ≤ T * (1 - D / (Q:ℝ)) := by
    unfold D P Q
    push_cast
    exact h
  have dq : D < Q := by
    have a : 0 < T * (1 - D / (Q:ℝ)) := lt_of_lt_of_le (by positivity) gain
    have b := pos_of_mul_pos_right a tt.le
    have c := (div_lt_one (by positivity : (0:ℝ) < Q)).mp (sub_pos.mp b)
    exact_mod_cast c
  have uu : 0 < u := Nat.div_pos dq.le dd
  have ww : 0 < W := Nat.mul_pos dd uu
  have sz : Q < D + W := by
    have a : Q % D + W = Q := Nat.mod_add_div Q D
    have := Nat.mod_lt Q dd
    omega
  have plo (i : Fin 3) : p 0 ≤ p i := mp.monotone (by omega)
  have gap (i j : Fin 3) : p i < q j :=
    lt_of_le_of_lt (mp.monotone (show i ≤ 2 by omega))
      (lt_of_lt_of_le h2 (mq.monotone (by omega)))
  have topq (i : Fin 3) : q i < n :=
    lt_of_le_of_lt (mq.monotone (show i ≤ 2 by omega)) h3
  have twoP (i : Fin 3) : 2 < p i := by
    have a := (hp 0).two_le
    have b := mp (show 0 < (2 : Fin 3) by decide)
    have c := gap 2 2
    have d : n < p 0 ^ 2 := by
      exact_mod_cast (Real.sqrt_lt (by positivity : (0:ℝ) ≤ n)
        (by positivity : (0:ℝ) ≤ p 0)).mp h1
    have := plo i
    by_contra! e
    have z : p 0 = 2 := by omega
    rw [z] at d
    omega
  have cP : Nat.Coprime 2 P := Nat.Coprime.prod_right fun i _ =>
    (Nat.coprime_primes Nat.prime_two (hp i)).mpr (twoP i).ne
  have cQ : Nat.Coprime 2 Q := Nat.Coprime.prod_right fun i _ =>
    (Nat.coprime_primes Nat.prime_two (hq i)).mpr ((twoP i).trans (gap i i)).ne
  have wq : W < Q := by
    have a : Q % D + W = Q := Nat.mod_add_div Q D
    have b : Q % D ≠ 0 := by
      intro e
      exact Nat.prime_two.coprime_iff_not_dvd.mp cQ
        (dvd_trans (show 2 ∣ D from dvd_mul_of_dvd_left (by decide : 2 ∣ 4) P)
          (Nat.dvd_of_mod_eq_zero e))
    omega
  obtain ⟨r, el, hl⟩ := (splitH q hq mq.injective Finset.univ L ll (by
    intro i _
    exact bigVal (hq i) (h1.trans (by exact_mod_cast gap 0 i)) (topq i))).1
  change L = Q * r at el
  change H L = F * H r at hl
  have rr : 0 < r := Nat.pos_of_mul_pos_left (el ▸ ll : 0 < Q*r)
  have ha : H (P*r) = E * H r := (splitH p hp mp.injective Finset.univ r rr (by
    intro i _
    have cp : (p i).Coprime Q := Nat.Coprime.prod_right fun j _ =>
      (Nat.coprime_primes (hp i) (hq j)).mpr (gap i j).ne
    rw [← keepVal qq rr ((hp i).coprime_iff_not_dvd.mp cp), ← el]
    exact bigVal (hp i) (h1.trans_le (by exact_mod_cast plo i))
      ((gap i i).trans (topq i)))).2
  have pr := Nat.mul_pos pp rr
  have v : (P*r).factorization 2 = Nat.log 2 n := by
    rw [keepVal pp rr (Nat.prime_two.coprime_iff_not_dvd.mp cP),
      ← keepVal qq rr (Nat.prime_two.coprime_iff_not_dvd.mp cQ), ← el]
    exact Nat.factorization_lcmUpto n Nat.prime_two
  have mm := Nat.mul_pos ww rr
  refine ⟨W*r, mm, ?_, ?_, ?_⟩
  · change W*r < L
    rw [el]
    exact Nat.mul_lt_mul_of_pos_right wq rr
  · intro s hs
    obtain ⟨sp, sne, np, nq, nu⟩ := fixed s hs
    have nf : ¬ s ∣ 4 := by
      intro d
      have a := sp.dvd_of_dvd_pow (show s ∣ 2^2 from d)
      exact sne ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_two).mp a)
    have nw : ¬s ∣ W := by
      unfold W D
      rw [sp.dvd_mul, sp.dvd_mul]
      exact not_or.mpr ⟨not_or.mpr ⟨nf, np⟩, nu⟩
    change (W*r).factorization s = L.factorization s
    rw [keepVal ww rr nw, el, keepVal qq rr nq]
  · apply finishGain qq rr ll mm tt sz el rfl gain hl
    have b := Hfour pr hn v
    rw [ha] at b
    calc
      T * H r = (1 + (3:ℝ)/(8*n)) * (E * H r) := by unfold T; ring
      _ ≤ H (4*(P*r)) := b
      _ ≤ H (W*r) := Hmono (by positivity) mm ⟨u, by unfold W D; ring⟩

#print axioms deliver
