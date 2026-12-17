import Mathlib
open ArithmeticFunction
open scoped BigOperators
set_option linter.all false
set_option maxHeartbeats 1000000

noncomputable def D (a : ℕ) : ℝ := (sigma 1 a : ℝ) / a

lemma spos {a : ℕ} (ha : 0 < a) : 0 < (sigma 1 a : ℝ) := by
  exact_mod_cast (show 0 < sigma 1 a by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun i hi => Nat.pos_of_mem_divisors hi)
      ⟨a, Nat.mem_divisors.mpr ⟨dvd_refl _, ha.ne'⟩⟩)

lemma dp {a : ℕ} (ha : 0 < a) : 0 < D a :=
  div_pos (spos ha) (by positivity)

lemma stepD {a r e : ℕ} (ha : 0 < a) (hr : Nat.Prime r)
    (he : a.factorization r = e) (k : ℕ) :
    D (a * r^k) = D a * ((sigma 1 (r^(e+k)) : ℝ) /
      ((r:ℝ)^k * sigma 1 (r^e))) := by
  let b := a / r^e
  have eq : r^e * b = a := by unfold b; rw [← he]; exact Nat.ordProj_mul_ordCompl_eq_self a r
  have co : Nat.Coprime r b := by
    unfold b
    rw [← he]
    exact Nat.coprime_ordCompl hr ha.ne'
  have eq' : a * r^k = r^(e+k) * b := by rw [pow_add, mul_right_comm, eq]
  have rp := hr.pos
  have sp := spos (pow_pos rp e)
  unfold D
  rw [eq', isMultiplicative_sigma.map_mul_of_coprime (co.pow_left _),
      show sigma 1 a = sigma 1 (r^e) * sigma 1 b from
        eq ▸ isMultiplicative_sigma.map_mul_of_coprime (co.pow_left e)]
  rw [← eq']
  push_cast
  field_simp

lemma monoD {a t : ℕ} (ha : 0 < a) (ht : 0 < t) : D a ≤ D (a*t) := by
  induction t using Nat.recOnMul generalizing a with
  | zero => omega
  | one => simp
  | mul x y ih jh =>
    rw [← mul_assoc]
    have hx : 0 < x := Nat.pos_of_mul_pos_right ht
    exact (ih ha hx).trans (jh (mul_pos ha hx) (Nat.pos_of_mul_pos_left ht))
  | prime r hr =>
    let e := a.factorization r
    have hh := stepD ha hr (show a.factorization r = e from rfl) 1
    rw [pow_one, pow_one] at hh
    rw [hh]
    refine le_mul_of_one_le_right (dp ha).le ((one_le_div (mul_pos
      (by positivity) (spos (pow_pos ht e)))).mpr ?_)
    norm_cast
    rw [sigma_one_apply_prime_pow hr, sigma_one_apply_prime_pow hr,
      Finset.sum_range_succ' (fun i => r^i) (e+1), Finset.mul_sum]
    simp [pow_succ', Nat.add_comm]

lemma twoD {a n : ℕ} (ha : 0 < a) (hn : 0 < n)
    (he : a.factorization 2 = Nat.log 2 n) :
    D a * (1 + 3 / (8 * (n:ℝ))) < D (a*4) := by
  have form (i : ℕ) : (sigma 1 (2^i) : ℝ) = 2 * 2^i - 1 := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    push_cast
    induction i with
    | zero => norm_num
    | succ i ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [show 4 = (2:ℕ)^2 by decide, stepD ha Nat.prime_two he, form, form]
  push_cast
  refine mul_lt_mul_of_pos_left ?_ (dp ha)
  have hle : (2:ℝ)^Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hp : 0 < 2 * (2:ℝ)^Nat.log 2 n - 1 := by
    rw [← form]; exact spos (by positivity)
  rw [pow_add]
  field_simp
  linarith

lemma fmul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (r : ℕ) :
    (x*y).factorization r = x.factorization r + y.factorization r := by
  rw [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply]

variable {v : Fin 3 → ℕ}

lemma pp (hv : ∀ i, Nat.Prime (v i)) (s : Finset (Fin 3)) :
    0 < ∏ i ∈ s, v i := Finset.prod_pos fun i _ => (hv i).pos

lemma fp (hv : ∀ i, Nat.Prime (v i)) (s : Finset (Fin 3)) (r : ℕ)
    (hne : ∀ i ∈ s, v i ≠ r) : (∏ i ∈ s, v i).factorization r = 0 := by
  rw [Nat.factorization_prod (fun i _ => (hv i).ne_zero), Finsupp.finset_sum_apply]
  exact Finset.sum_eq_zero fun i hi => by rw [(hv i).factorization, Finsupp.single_eq_of_ne (hne i hi).symm]

lemma fp1 (hv : ∀ i, Nat.Prime (v i)) (mv : StrictMono v) (i : Fin 3) :
    (∏ j, v j).factorization (v i) = 1 := by
  rw [Nat.factorization_prod (fun j _ => (hv j).ne_zero), Finsupp.finset_sum_apply,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _), (hv i).factorization_self]
  intro j _ h
  rw [(hv j).factorization, Finsupp.single_eq_of_ne (show v i ≠ v j from fun he => h (mv.injective he).symm)]

lemma prodD {a e : ℕ} (ha : 0 < a) (hv : ∀ i, Nat.Prime (v i)) (mv : StrictMono v)
    (he : ∀ i, a.factorization (v i) = e) (s : Finset (Fin 3)) :
    D (a * ∏ i ∈ s, v i) = D a * ∏ i ∈ s,
      ((sigma 1 (v i^(e+1)) : ℝ) / ((v i:ℝ) * sigma 1 (v i^e))) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs := mul_pos ha (pp hv s)
    have h : (a * ∏ j ∈ s, v j).factorization (v i) = e := by
      rw [fmul ha (pp hv s), he, fp hv s (v i) (fun j hj hji => hi (mv.injective hji ▸ hj)), add_zero]
    have h' := stepD hs (hv i) h 1
    rw [pow_one, pow_one] at h'
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_comm (v i) (s.prod v),
      ← mul_assoc, h', ih]
    ring

lemma ratio0 {r : ℕ} (hr : Nat.Prime r) :
    (sigma 1 (r^(0+1)) : ℝ) / ((r:ℝ) * sigma 1 (r^0)) = 1 + 1/(r:ℝ) := by
  have := hr.pos
  rw [sigma_one_apply_prime_pow hr, sigma_one_apply_prime_pow hr]
  norm_num [Finset.sum_range_succ]
  field_simp
  <;> ring

lemma ratio1 {r : ℕ} (hr : Nat.Prime r) :
    (sigma 1 (r^(1+1)) : ℝ) / ((r:ℝ) * sigma 1 (r^1)) = 1 + 1/((r:ℝ)*(r+1)) := by
  have := hr.pos
  rw [sigma_one_apply_prime_pow hr, sigma_one_apply_prime_pow hr]
  norm_num [Finset.sum_range_succ]
  rw [add_comm 1 (r:ℝ)]
  field_simp
  <;> ring

lemma finishD {a P Q t : ℕ} {A B C G : ℝ}
    (ha : 0 < a) (hp : 0 < P) (hq : 0 < Q) (ht : 0 < t)
    (hb : 0 < B) (hc : 0 < C)
    (h : G * A ≤ B * C * (1 - 4 * (P:ℝ) / Q))
    (hu : Q < t * (4*P) + 4*P)
    (hA : D (a*Q) = D a * A)
    (hB : D (a*P) = D a * B)
    (hC : D (a*P) * C < D (a*P*4)) :
    G * (sigma 1 (a*Q) : ℝ) < (sigma 1 (a*P*4*t) : ℝ) := by
  have eq (x : ℕ) (hx : 0 < x) : (sigma 1 x : ℝ) = D x * x :=
    (div_mul_cancel₀ _ (by positivity : (x:ℝ) ≠ 0)).symm
  rw [eq _ (mul_pos ha hq), eq _ (by positivity), hA]
  have hu' : (Q:ℝ) < t * (4*(P:ℝ)) + 4*P := by exact_mod_cast hu
  have hl : (Q:ℝ) - 4 * P < P * 4 * t := by linarith
  have hd := dp ha
  have hD := hC.trans_le (monoD (by positivity) ht)
  rw [hB] at hD
  push_cast
  calc
    _ = D a * a * (G*A) * Q := by ring
    _ ≤ D a * a * (B*C*(1 - 4*(P:ℝ)/Q)) * Q := by gcongr
    _ = D a * a * B * C * ((Q:ℝ) - 4*P) := by field_simp
    _ < D a * a * B * C * ((P:ℝ)*4*t) := mul_lt_mul_of_pos_left hl (by positivity)
    _ = D a * B * C * ((a:ℝ)*P*4*t) := by ring
    _ < _ := mul_lt_mul_of_pos_right hD (by positivity)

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
  let t := Q / (4 * P)
  have hP : 0 < P := pp hp _
  have hQ : 0 < Q := pp hq _
  have pq (i j : Fin 3) : p i < q j :=
    lt_of_le_of_lt (mp.monotone (show i ≤ 2 by omega))
      (h2.trans_le (mq.monotone (Fin.zero_le _)))
  have qn (i : Fin 3) : q i < n :=
    lt_of_le_of_lt (mq.monotone (show i ≤ 2 by omega)) h3
  have sq : n < p 0 ^ 2 := by
    exact_mod_cast (Real.sqrt_lt (by positivity) (by positivity)).mp h1
  have p2 (i : Fin 3) : 2 < p i := by
    have hl := mp.monotone (Fin.zero_le i)
    have h4 : 4 ≤ n := by have := (hp 0).two_le; have := pq 0 0; have := qn 0; omega
    by_contra! he
    have : p 0 ^ 2 ≤ 2^2 := Nat.pow_le_pow_left (hl.trans he) _
    omega
  have q2 (i : Fin 3) : 2 < q i := (p2 0).trans (pq 0 i)
  have dv : Q ∣ n.lcmUpto := by
    change (∏ i, id (q i)) ∣ n.lcmUpto
    rw [← Finset.prod_image (f := id) (g := q) mq.injective.injOn]
    apply Finset.prod_primes_dvd
    · simp only [Finset.mem_image, forall_exists_index, and_imp]
      rintro _ i _ rfl
      exact (hq i).prime
    · intro b hb
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨(hq i).pos, (qn i).le⟩)
  obtain ⟨a, ea⟩ := dv
  rw [mul_comm] at ea
  have ha : 0 < a := Nat.pos_of_mul_pos_right (ea ▸ Nat.lcmUpto_pos n : 0 < a*Q)
  have fac (r : ℕ) (hr : Nat.Prime r) :
      a.factorization r + Q.factorization r = Nat.log r n := by
    rw [← fmul ha hQ, ← ea, Nat.factorization_lcmUpto n hr]
  have one (r : ℕ) (hl : p 0 ≤ r) (hu : r < n) : Nat.log r n = 1 :=
    (Nat.log_eq_iff (Or.inl one_ne_zero)).mpr
      ⟨by simpa using hu.le, sq.trans_le (Nat.pow_le_pow_left hl _)⟩
  have aq (i : Fin 3) : a.factorization (q i) = 0 := by
    have hh := fac _ (hq i)
    rw [one _ (pq 0 i).le (qn i), show Q.factorization (q i) = 1 from fp1 hq mq i] at hh
    omega
  have ap (i : Fin 3) : a.factorization (p i) = 1 := by
    have hh := fac _ (hp i)
    rw [one _ (mp.monotone (Fin.zero_le i)) ((pq i 0).trans (qn 0)),
      show Q.factorization (p i) = 0 from fp hq _ _ (fun j _ => (pq i j).ne'), add_zero] at hh
    exact hh
  have qz : Q.factorization 2 = 0 := fp hq _ _ (fun i _ => (q2 i).ne')
  have az : (a*P).factorization 2 = Nat.log 2 n := by
    have hh := fac 2 Nat.prime_two
    rw [fmul ha hP, show P.factorization 2 = 0 from fp hp _ _ (fun i _ => (p2 i).ne'),
      ← qz]
    exact hh
  let A := ∏ i, (1 + (1 : ℝ) / q i)
  let B := ∏ i, (1 + (1 : ℝ) / (p i * (p i + 1)))
  let C := 1 + (3 : ℝ) / (8 * n)
  have hA : D (a*Q) = D a * A := by
    unfold Q A
    rw [prodD ha hq mq aq]
    exact congrArg (D a * ·) (Finset.prod_congr rfl fun i _ => ratio0 (hq i))
  have hB : D (a*P) = D a * B := by
    unfold P B
    rw [prodD ha hp mp ap]
    exact congrArg (D a * ·) (Finset.prod_congr rfl fun i _ => ratio1 (hp i))
  have hC : D (a*P) * C < D (a*P*4) := twoD (mul_pos ha hP) hn az
  have hb : 0 < B := Finset.prod_pos fun i _ => by positivity
  have hc : 0 < C := by unfold C; positivity
  have h' : (1 + g/n) * A ≤ B * C * (1 - 4 * (P:ℝ) / Q) := by
    unfold P Q
    rw [Nat.cast_prod, Nat.cast_prod]
    exact h
  have ht : 0 < t := by
    have haa : 0 < A := Finset.prod_pos fun i _ => by positivity
    have hd := lt_of_lt_of_le (by positivity) h'
    have hd' := pos_of_mul_pos_right hd (mul_pos hb hc).le
    have hl := (div_lt_one (show 0 < (Q:ℝ) by positivity)).mp (sub_pos.mp hd')
    exact Nat.div_pos (by exact_mod_cast hl.le) (by positivity)
  have hu : Q < t * (4*P) + 4*P := Nat.lt_div_mul_add (by positivity)
  rw [ea]
  refine ⟨a*P*4*t, by positivity, ?_, ?_, finishD ha hP hQ ht hb hc h' hu hA hB hC⟩
  · have lt : t*(4*P) < Q := by
      refine lt_of_le_of_ne (Nat.div_mul_le_self Q (4*P)) ?_
      intro he
      have hz : (t*(4*P)).factorization 2 = 0 := he.symm ▸ qz
      rw [fmul ht (by positivity), fmul (by decide) hP,
        show Nat.factorization 4 2 = 2 by rw [show 4 = (2:ℕ)*2 by decide, fmul (by decide) (by decide), Nat.prime_two.factorization_self]] at hz
      omega
    rw [show a*P*4*t = a*(t*(4*P)) by ring]
    exact Nat.mul_lt_mul_of_pos_left lt ha
  · intro s hs
    obtain ⟨pr, ne, np, nq, nt⟩ := fixed s hs
    have nf : ¬ s ∣ 4 := fun hd =>
      ne ((Nat.prime_two.dvd_iff_eq pr.ne_one).mp
        (pr.dvd_of_dvd_pow (show s ∣ 2^2 from hd))).symm
    rw [fmul (by positivity) ht, fmul (by positivity) (by decide), fmul ha hP, fmul ha hQ,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ s ∣ P from np),
      Nat.factorization_eq_zero_of_not_dvd nf,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ s ∣ t from nt),
      Nat.factorization_eq_zero_of_not_dvd (show ¬ s ∣ Q from nq)]

#print axioms deliver
