import Mathlib
open ArithmeticFunction Finset
open scoped BigOperators

noncomputable def H (x : ℕ) : ℝ := (sigma 1 x : ℝ) / x

lemma sigpos {x : ℕ} (hx : 0 < x) : 0 < (sigma 1 x : ℝ) := by
  rw [sigma_one_apply]
  exact_mod_cast sum_pos (fun i hi => Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hi).1 hx)
    ⟨x, Nat.mem_divisors.mpr ⟨dvd_refl _, hx.ne'⟩⟩

lemma Hmono {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : H x ≤ H (y*x) := by
  unfold H
  rw [Nat.cast_mul, div_le_div_iff₀ (by positivity) (by positivity), mul_left_comm]
  have e : y * sigma 1 x ≤ sigma 1 (y*x) := by
    rw [sigma_one_apply, sigma_one_apply, mul_sum]
    rw [← sum_image (g := fun i => y*i) (f := fun i => i)
      (show Set.InjOn (fun i => y*i) (↑x.divisors) from
        fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hy h)]
    apply sum_le_sum_of_subset
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp hi).1, by positivity⟩
  nlinarith [mul_le_mul_of_nonneg_right (show (y:ℝ) * sigma 1 x ≤ sigma 1 (y*x) by exact_mod_cast e)
    (Nat.cast_nonneg (α := ℝ) x)]

lemma Hmul {x y : ℕ} (h : x.Coprime y) : H (x*y) = H x * H y := by
  unfold H
  rw [isMultiplicative_sigma.map_mul_of_coprime h, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]

lemma Hstep {x p k d : ℕ} {c : ℝ} (hx : 0 < x) (hp : Nat.Prime p)
    (hk : x.factorization p = k) (hc : H (p^(d+k)) = c * H (p^k)) :
    H (p^d*x) = c * H x := by
  have h := Nat.coprime_ordCompl hp hx.ne'
  have e := Nat.ordProj_mul_ordCompl_eq_self x p
  rw [hk] at h e
  generalize x / p ^ k = r at h e
  rw [← e, ← mul_assoc, ← pow_add, Hmul (h.pow_left _), hc, Hmul (h.pow_left _), mul_assoc]

lemma Hpow {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    H (p^k) = (∑ i ∈ range (k+1), (p:ℝ)^i) / (p:ℝ)^k := by
  simp [H, sigma_one_apply_prime_pow hp]

lemma Hup {p : ℕ} (hp : Nat.Prime p) :
    H (p^(1+1)) = (1 + 1 / ((p:ℝ)*(p+1))) * H (p^1) := by
  have := hp.pos
  rw [Hpow hp, Hpow hp]
  norm_num [sum_range_succ]
  field_simp
  ring

lemma Hnew {p : ℕ} (hp : Nat.Prime p) :
    H (p^(1+0)) = (1 + 1 / (p:ℝ)) * H (p^0) := by
  have := hp.pos
  rw [Hpow hp, Hpow hp]
  norm_num [sum_range_succ]
  field_simp
  ring

lemma Htwo (k : ℕ) : H (2^k) = 2 - 1 / (2:ℝ)^k := by
  rw [Hpow Nat.prime_two]
  push_cast
  have e : (∑ i ∈ range (k+1), (2:ℝ)^i) = 2^(k+1)-1 := by
    simpa [show (2:ℝ)-1=1 by norm_num] using geom_sum_mul (2:ℝ) (k+1)
  rw [e, pow_succ]
  field_simp

set_option maxHeartbeats 200000
lemma HfourAux {k n : ℕ} (hle : 2^k ≤ n) :
    1 + 3 / (8 * (n:ℝ)) ≤ H (2^(2+k)) / H (2^k) := by
  have h : (2:ℝ)^k ≤ n := by exact_mod_cast hle
  have hp : 0 < H (2^k) := by unfold H; exact div_pos (sigpos (by positivity)) (by positivity)
  rw [le_div_iff₀ hp, add_mul, one_mul]
  have e : H (2^k) ≤ 2 := by rw [Htwo]; exact sub_le_self _ (by positivity)
  calc
    _ ≤ H (2^k) + 3 / (8 * (2:ℝ)^k) * 2 := by
      gcongr
    _ = _ := by rw [Htwo, Htwo, pow_add]; field_simp; ring

lemma Hfour {k x n : ℕ} (hx : 0 < x)
    (he : x.factorization 2 = k) (hle : 2^k ≤ n) :
    (1 + 3 / (8 * (n:ℝ))) * H x ≤ H (4*x) := by
  have hc := HfourAux hle
  have hp : 0 < H (2^k) := by unfold H; exact div_pos (sigpos (by positivity)) (by positivity)
  have E := Hstep (k:=k) (d:=2) (c:= H (2^(2+k)) / H (2^k)) hx Nat.prime_two he (div_mul_cancel₀ _ hp.ne').symm
  rw [← show (2:ℕ)^2 = 4 by rfl, E]
  refine mul_le_mul_of_nonneg_right hc ?_
  unfold H; positivity

variable {p : Fin 3 → ℕ}

lemma fprod (hp : ∀ i, Nat.Prime (p i)) (s : Finset (Fin 3)) (r : ℕ) :
    (s.prod p).factorization r = ∑ i ∈ s, if p i = r then 1 else 0 := by
  rw [Nat.factorization_prod (fun i _ => (hp i).ne_zero), Finsupp.finsetSum_apply]
  simp_rw [fun i => (hp i).factorization, Finsupp.single_apply]

lemma fzero (hp : ∀ i, Nat.Prime (p i)) (s : Finset (Fin 3)) {r : ℕ}
    (h : ∀ i ∈ s, p i ≠ r) : (s.prod p).factorization r = 0 := by
  rw [fprod hp]
  exact sum_eq_zero fun i hi => ite_eq_right (h i hi)

lemma fone (hp : ∀ i, Nat.Prime (p i)) (mp : StrictMono p) (i : Fin 3) :
    (∏ j, p j).factorization (p i) = 1 := by
  rw [fprod hp, sum_eq_single_of_mem i (mem_univ i)
    (fun j _ hj => ite_eq_right (fun h => hj (mp.injective h))), ite_eq_left rfl]

lemma Hprod {x k : ℕ} {c : Fin 3 → ℝ}
    (hx : 0 < x) (hp : ∀ i, Nat.Prime (p i)) (mp : StrictMono p)
    (he : ∀ i, x.factorization (p i) = k)
    (hc : ∀ i, H (p i^(1+k)) = c i * H (p i^k)) (s : Finset (Fin 3)) :
    H (s.prod p * x) = s.prod c * H x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h : 0 < s.prod p := prod_pos fun j _ => (hp j).pos
    have e : (s.prod p * x).factorization (p i) = k := by
      rw [Nat.factorization_mul h.ne' hx.ne', Finsupp.add_apply, he,
        fzero (r:=p i) hp s (fun j hj eq => hi (mp.injective eq ▸ hj)), zero_add]
    have t := Hstep (Nat.mul_pos h hx) (hp i) e (hc i)
    rw [pow_one] at t
    rw [prod_insert hi, prod_insert hi, mul_assoc, t, ih, mul_assoc]

lemma large_exp {n r : ℕ} (hr : Nat.Prime r) (lo : Real.sqrt n < r) (hi : r < n) :
    n.lcmUpto.factorization r = 1 := by
  rw [Nat.factorization_lcmUpto n hr, Nat.log_eq_one_iff]
  refine ⟨?_, hr.one_lt, hi.le⟩
  have e := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have t : (n:ℝ) < r * (r:ℝ) := by nlinarith [Real.sqrt_nonneg (n:ℝ)]
  exact_mod_cast t

lemma finishGain {L M : ℕ} {a b c d : ℝ}
    (hl : 0 < L) (hm : 0 < M) (hc : 0 < c)
    (h : a*b ≤ c*d)
    (hM : d * (L:ℝ) < M) {z : ℝ} (hz' : 0 < z)
    (e : H L = b*z) (f : c*z ≤ H M) :
    a * (sigma 1 L : ℝ) < sigma 1 M := by
  have E (x : ℕ) (hx : 0 < x) : (sigma 1 x : ℝ) = H x * x := by
    unfold H
    rw [div_mul_cancel₀ _ (by positivity)]
  rw [E L hl, E M hm, e]
  calc
    _ = a*b * (z*L) := by ring
    _ ≤ c*d * (z*L) := by gcongr
    _ = c*z * (d*L) := by ring
    _ < c*z * M := by gcongr
    _ ≤ _ := by gcongr

set_option maxHeartbeats 1500000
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
  have sep (i j : Fin 3) : p i < q j :=
    lt_of_le_of_lt (mp.monotone (show i ≤ 2 by decide +revert))
      (h2.trans_le (mq.monotone (show 0 ≤ j by decide +revert)))
  have lo (i : Fin 3) : Real.sqrt n < p i :=
    h1.trans_le (by exact_mod_cast mp.monotone (show 0 ≤ i by decide +revert))
  have hi (j : Fin 3) : q j < n :=
    lt_of_le_of_lt (mq.monotone (show j ≤ 2 by decide +revert)) h3
  have eQ (j) := large_exp (hq j) ((lo 0).trans (by exact_mod_cast sep 0 j)) (hi j)
  let P := ∏ i, p i
  let Q := ∏ i, q i
  let L := n.lcmUpto
  have hP : 0 < P := prod_pos fun i _ => (hp i).pos
  have hQ : 0 < Q := prod_pos fun i _ => (hq i).pos
  have hL : 0 < L := Nat.lcmUpto_pos _
  have dv : Q ∣ L := by
    apply (Nat.factorization_le_iff_dvd hQ.ne' hL.ne').mp
    intro r
    by_cases t : ∃ j, q j = r
    · obtain ⟨j,rfl⟩ := t
      exact le_of_eq ((fone hq mq j).trans (eQ j).symm)
    · rw [show Q.factorization r = 0 from fzero hq univ (fun j _ e => t ⟨j,e⟩)]
      exact Nat.zero_le _
  let R := L / Q
  have eq : Q*R = L := Nat.mul_div_cancel' dv
  have hr : 0 < R := Nat.div_pos (Nat.le_of_dvd hL dv) hQ
  have two (i) : 2 < q i := lt_of_le_of_lt (hp 0).two_le (sep 0 i)
  have oddQ : Q.factorization 2 = 0 := fzero hq univ fun i _ => (two i).ne'
  have np (i) := (hp i).pos
  have nq (i) := (hq i).pos
  have nn : 0 < n := hn
  rw [← Nat.cast_prod, ← Nat.cast_prod] at h
  let A := ∏ i, (1 + (1 : ℝ) / (p i * (p i + 1)))
  let B := ∏ i, (1 + (1 : ℝ) / q i)
  have ha : 0 < A := prod_pos fun i _ => by have := np i; positivity
  have hb : 0 < B := prod_pos fun i _ => by have := nq i; positivity
  change (1 + g / n) * B ≤ A * (1 + 3 / (8 * (n:ℝ))) * (1 - 4 * P / (Q:ℝ)) at h
  have hd : 0 < 1 - 4 * P / (Q:ℝ) :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h) (by positivity)
  have lt : 4*P < Q := by
    have := (div_lt_iff₀ (by positivity : 0 < (Q:ℝ))).mp (sub_pos.mp hd)
    rw [one_mul] at this
    exact_mod_cast this
  let u := Q / (4*P)
  have hu : 0 < u := Nat.div_pos lt.le (by positivity)
  have rem : Q % (4*P) ≠ 0 := by
    intro t
    have d : 2 ∣ Q := dvd_trans (by exact dvd_mul_of_dvd_left (by decide : 2 ∣ 4) P)
      (Nat.dvd_of_mod_eq_zero t)
    have := Nat.prime_two.factorization_pos_of_dvd hQ.ne' d
    omega
  let M := u*(4*(P*R))
  have em : M = (4*P*u)*R := by unfold M; ring
  have hm : 0 < M := by rw [em]; positivity
  have de : Q % (4*P) + 4*P*u = Q := Nat.mod_add_div _ _
  refine ⟨M, hm, ?_, ?_, ?_⟩
  · change M < L
    rw [em, ← eq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hr
  · intro s hs
    obtain ⟨hs',h2s,ps,qs,us⟩ := fixed s hs
    have fs : ¬s ∣ 4 := by
      rw [show (4:ℕ) = 2*2 by rfl, hs'.dvd_mul]
      simp [Nat.prime_dvd_prime_iff_eq hs' Nat.prime_two, h2s]
    change M.factorization s = L.factorization s
    rw [em, ← eq, Nat.factorization_mul (by positivity) hr.ne',
      Nat.factorization_mul hQ.ne' hr.ne', Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd qs,
      Nat.factorization_eq_zero_of_not_dvd (show ¬s ∣ 4*P*u by
        rw [hs'.dvd_mul, hs'.dvd_mul]; exact not_or.mpr ⟨not_or.mpr ⟨fs, ps⟩, us⟩)]
  · have gap : (1 - 4 * P / (Q:ℝ)) * L < M := by
      have t := Nat.mod_lt Q (by positivity : 0 < 4*P)
      have t' : (Q:ℝ) < 4*P + 4*P*(u:ℝ) := by exact_mod_cast (show Q < 4*P + 4*P*u by omega)
      rw [em, ← eq]
      push_cast
      rw [← mul_assoc]
      apply mul_lt_mul_of_pos_right _ (by positivity)
      rw [sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
      linarith
    have er (r) : R.factorization r = L.factorization r - Q.factorization r := by
      unfold R
      rw [Nat.factorization_div dv, Finsupp.tsub_apply]
    have eqr (i) : R.factorization (q i) = 0 := by
      rw [er, fone hq mq, eQ]
    have epr (i) : R.factorization (p i) = 1 := by
      rw [er, fzero hq univ (r:=p i) (fun j _ => (sep i j).ne'),
        large_exp (hp i) (lo i) ((sep i 0).trans (hi 0))]
    have ep2 : 2 < p 0 := by
      by_contra! bad
      have t := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
      have b : (p 0:ℝ) ≤ 2 := by exact_mod_cast bad
      have c : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n from by have := two 2; omega)
      nlinarith [Real.sqrt_nonneg (n:ℝ)]
    have et : (P*R).factorization 2 = Nat.log 2 n := by
      rw [Nat.factorization_mul hP.ne' hr.ne', Finsupp.add_apply,
        fzero hp univ (r:=2) (fun i _ => (ep2.trans_le (mp.monotone (show 0 ≤ i by decide +revert))).ne'),
        er, oddQ, Nat.sub_zero, zero_add, Nat.factorization_lcmUpto n Nat.prime_two]
    refine finishGain hL hm (by positivity) h gap
      (z:=H R) (by unfold H; exact div_pos (sigpos hr) (by positivity)) ?_ ?_
    · change H L = B * H R
      rw [← eq]
      exact Hprod hr hq mq eqr (fun i => Hnew (hq i)) univ
    · have a : H (P*R) = A * H R := Hprod hr hp mp epr (fun i => Hup (hp i)) univ
      apply le_trans _ (Hmono (x:=4*(P*R)) (by positivity) hu)
      apply le_trans _ (Hfour (Nat.mul_pos hP hr) et (Nat.pow_log_le_self 2 nn.ne'))
      rw [a]
      exact le_of_eq (by ring)

#print axioms deliver
