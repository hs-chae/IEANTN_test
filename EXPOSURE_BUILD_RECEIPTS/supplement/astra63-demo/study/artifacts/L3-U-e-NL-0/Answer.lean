import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
open ArithmeticFunction
open scoped BigOperators

noncomputable def D (x : ℕ) : ℝ := (sigma 1 x : ℝ) / x

lemma dpos {x : ℕ} (hx : 0 < x) : 0 < D x :=
  div_pos (by exact_mod_cast sigma_pos 1 x hx.ne') (by positivity)

lemma extra {x b : ℕ} (hx : 0 < x) (hb : 0 < b) : D x ≤ D (x*b) := by
  have e : sigma 1 x * b ≤ sigma 1 (x*b) := by
    rw [sigma_one_apply, sigma_one_apply, Finset.sum_mul,
      ← Finset.sum_image (f := fun z : ℕ => z) (g := fun d : ℕ => d*b)
        (show Set.InjOn (fun d : ℕ => d*b) ↑x.divisors from
          fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hb h)]
    apply Finset.sum_le_sum_of_subset
    intro d hd
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp ha).1 b, by positivity⟩
  unfold D
  rw [Nat.cast_mul]
  field_simp
  exact_mod_cast e

lemma splitD {x p k : ℕ} (hx : 0 < x) (hp : p.Prime)
    (e : x.factorization p = k) :
    ∃ y : ℕ, 0 < y ∧ x = p^k*y ∧ p.Coprime y := by
  have a := Nat.ordProj_mul_ordCompl_eq_self x p
  rw [e] at a
  generalize x / p^k = y at a
  have hy : 0 < y := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at a; omega
  refine ⟨y,hy,a.symm,hp.coprime_iff_not_dvd.mpr ?_⟩
  rw [hp.dvd_iff_one_le_factorization hy.ne']
  rw [← a, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hy.ne',
    Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,hp.factorization_self,
    smul_eq_mul,mul_one] at e
  omega

lemma decomp {y p : ℕ} (hp : p.Prime) (co : p.Coprime y) (k : ℕ) :
    D (p^k*y) = ((∑ j ∈ Finset.range (k+1), (p:ℝ)^j) / (p:ℝ)^k) * D y := by
  unfold D
  rw [isMultiplicative_sigma.map_mul_of_coprime (co.pow_left k),
    sigma_one_apply_prime_pow hp]
  push_cast
  rw [div_mul_div_comm]

noncomputable def gain (p : ℕ) := 1 + (1 : ℝ) / (p * (p + 1))
noncomputable def cost (p : ℕ) := 1 + (1 : ℝ) / p

lemma removeQ {x p : ℕ} (hx : 0 < x) (hp : p.Prime)
    (e : x.factorization p = 1) :
    ∃ y : ℕ, 0 < y ∧ x = p*y ∧ D x = cost p * D y := by
  obtain ⟨y,hy,a,c⟩ := splitD hx hp e
  refine ⟨y,hy,by simpa using a,?_⟩
  rw [a,decomp hp c]
  congr 1
  have := hp.pos
  simp [Finset.sum_range_succ,cost]
  field_simp
  ring

lemma addP {x p : ℕ} (hx : 0 < x) (hp : p.Prime)
    (e : x.factorization p = 1) :
    D (p*x) = gain p * D x := by
  obtain ⟨y,hy,a,c⟩ := splitD hx hp e
  rw [a,← mul_assoc,← pow_succ',decomp hp c,decomp hp c,← mul_assoc]
  congr 1
  have := hp.pos
  simp [Finset.sum_range_succ,gain]
  field_simp
  ring

lemma add4 {n x : ℕ} (hn : 1 ≤ n) (hx : 0 < x)
    (e : x.factorization 2 = Nat.log 2 n) :
    (1 + (3:ℝ)/(8*n))*D x ≤ D (4*x) := by
  obtain ⟨y,hy,a,c⟩ := splitD hx Nat.prime_two e
  let k := Nat.log 2 n
  have geom (j : ℕ) : (∑ i ∈ Finset.range (j+1), ((2:ℕ):ℝ)^i) = 2*2^j-1 := by
    simpa [pow_succ',show (2:ℝ)-1=1 by norm_num] using geom_sum_mul (2:ℝ) (j+1)
  rw [a,← mul_assoc, show 4 * 2^Nat.log 2 n = 2^(k+2) by rw [pow_add]; unfold k; ring,
    decomp Nat.prime_two c,decomp Nat.prime_two c,geom,geom,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (dpos hy).le
  change (1 + (3:ℝ)/(8*n))*((2*2^k-1)/↑(2:ℕ)^k) ≤ _
  push_cast
  rw [pow_add]
  have h : (2:ℝ)^k ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  field_simp
  linarith

lemma elsewhere {a b s : ℕ} (ha : a.Prime) (hb : 0 < b) (hs : s.Prime) (ne : s ≠ a) :
    (a*b).factorization s = b.factorization s := by
  rw [Nat.factorization_mul ha.ne_zero hb.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (mt (Nat.prime_dvd_prime_iff_eq hs ha).mp ne),zero_add]

lemma take3 {x : ℕ} (hx : 0 < x) (q : Fin 3 → ℕ) (hq : ∀ i, Nat.Prime (q i))
    (mq : StrictMono q) (eq : ∀ i, x.factorization (q i) = 1) :
    ∃ y : ℕ, 0 < y ∧ x = (∏ i, q i)*y ∧ D x = (∏ i, cost (q i))*D y := by
  obtain ⟨a,ha,ea,da⟩ := removeQ hx (hq 0) (eq 0)
  have va (i : Fin 3) (hi : 0 < i) : a.factorization (q i) = 1 := by
    rw [← elsewhere (hq 0) ha (hq i) (mq hi).ne',← ea,eq]
  obtain ⟨b,hb,eb,db⟩ := removeQ ha (hq 1) (va 1 (by decide))
  have vb : b.factorization (q 2) = 1 := by
    rw [← elsewhere (hq 1) hb (hq 2) (mq (show 1 < 2 by decide)).ne',← eb,va 2 (by decide)]
  obtain ⟨y,hy,ec,dc⟩ := removeQ hb (hq 2) vb
  refine ⟨y,hy,?_,?_⟩
  · rw [ea,eb,ec,Fin.prod_univ_three]; ring
  · rw [da,db,dc,Fin.prod_univ_three]; ring

lemma put3 {x : ℕ} (hx : 0 < x) (p : Fin 3 → ℕ) (hp : ∀ i, Nat.Prime (p i))
    (mp : StrictMono p) (ep : ∀ i, x.factorization (p i) = 1) :
    D ((∏ i, p i)*x) = (∏ i, gain (p i))*D x := by
  have h := (hp 2).pos
  have t := (hp 1).pos
  have e1 : (p 2*x).factorization (p 1) = 1 := by
    rw [elsewhere (hp 2) hx (hp 1) (mp (by decide : 1 < 2)).ne,ep]
  have e0 : (p 1*(p 2*x)).factorization (p 0) = 1 := by
    rw [elsewhere (hp 1) (by positivity : 0 < p 2*x) (hp 0) (mp (by decide : 0 < 1)).ne,
      elsewhere (hp 2) hx (hp 0) (mp (by decide : 0 < 2)).ne,ep]
  rw [Fin.prod_univ_three,Fin.prod_univ_three,mul_assoc,mul_assoc,
    addP (by positivity) (hp 0) e0,addP (by positivity) (hp 1) e1, addP hx (hp 2) (ep 2)]
  ring

lemma finishD {n P Q y L : ℕ} {G C g : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hy : 0 < y)
    (hL : L = Q*y) (hG : 0 < G)
    (dL : D L = C*D y)
    (du : G*D y ≤ D (P*(4*y)))
    (h : (1+g/n)*C ≤ G*(1-4*P/Q))
    (hb : 0 < Q/(4*P)) :
    (1 + g / n) * (sigma 1 L : ℝ) <
      (sigma 1 (P*(4*y)*(Q/(4*P))) : ℝ) := by
  let b := Q/(4*P)
  let m := P*(4*y)*b
  have hm : 0 < m := by unfold m; change 0 < b at hb; positivity
  have hl : 0 < L := by rw [hL]; positivity
  have size : (1-4*(P:ℝ)/Q)*L < m := by
    have low : (Q:ℝ) < 4*P*((b:ℝ)+1) := by
      exact_mod_cast Nat.lt_mul_div_succ Q (by positivity : 0 < 4*P)
    rw [hL]
    unfold m
    push_cast
    calc
      _ = ((Q:ℝ)-4*P)*y := by field_simp
      _ < 4*P*b*y := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = _ := by ring
  have normD (w : ℕ) (hw : 0 < w) : (sigma 1 w : ℝ) = D w*w :=
    (div_mul_cancel₀ _ (by positivity : (w:ℝ) ≠ 0)).symm
  rw [normD L hl, normD m hm,dL]
  calc
    _ = (1+g/n)*C*(D y*L) := by ring
    _ ≤ G*(1-4*P/Q)*(D y*L) :=
      mul_le_mul_of_nonneg_right h (mul_nonneg (dpos hy).le (by positivity))
    _ = (G*D y)*((1-4*P/Q)*L) := by ring
    _ < (G*D y)*m := mul_lt_mul_of_pos_left size (mul_pos hG (dpos hy))
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (du.trans (extra (by positivity) hb)) (by positivity)

lemma unchanged {u v s : ℕ} (hu : 0 < u) (hv : 0 < v) (hs : ¬s ∣ u) :
    (u*v).factorization s = v.factorization s := by
  rw [Nat.factorization_mul hu.ne' hv.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hs,zero_add]

lemma avoid {s : ℕ} (hs : s.Prime) (q : Fin 3 → ℕ)
    (hq : ∀ i, Nat.Prime (q i)) (hne : ∀ i, s < q i) : ¬s ∣ ∏ i, q i := by
  have t (i : Fin 3) : ¬s ∣ q i := mt (Nat.prime_dvd_prime_iff_eq hs (hq i)).mp (hne i).ne
  simp only [Fin.prod_univ_three,hs.dvd_mul,t,or_self,not_false_eq_true]

lemma not4 {s : ℕ} (hs : s.Prime) (ne : s ≠ 2) : ¬s ∣ 4 := by
  rw [show 4 = 2*2 by rfl,hs.dvd_mul,or_self,Nat.prime_dvd_prime_iff_eq hs Nat.prime_two]
  exact ne

set_option maxHeartbeats 1000000 in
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
  let b := Q / (4*P)
  have hP : 0 < P := Finset.prod_pos fun i _ => (hp i).pos
  have hQ : 0 < Q := Finset.prod_pos fun i _ => (hq i).pos
  let C := ∏ i, cost (q i)
  let R := ∏ i, gain (p i)
  let G := R*(1+(3:ℝ)/(8*n))
  have hC : 0 < C := Finset.prod_pos fun i _ => by unfold cost; positivity
  have hR : 0 < R := Finset.prod_pos fun i _ => by unfold gain; positivity
  have hG : 0 < G := by unfold G; positivity
  have H : (1+g/n)*C ≤ G*(1-4*P/Q) := by
    unfold P Q
    push_cast
    exact h
  have big : 4*P < Q := by
    have a : 0 < G*(1-4*(P:ℝ)/Q) := lt_of_lt_of_le (by positivity) H
    have d : 4*(P:ℝ)/Q < 1 := sub_pos.mp (pos_of_mul_pos_right a hG.le)
    exact_mod_cast (div_lt_one (by positivity : (0:ℝ) < Q)).mp d
  have hb : 0 < b := Nat.div_pos big.le (by positivity)
  have pmin (i : Fin 3) : p 0 ≤ p i := mp.monotone (Fin.zero_le i)
  have pq (i j : Fin 3) : p i < q j :=
    lt_of_le_of_lt (mp.monotone (show i ≤ 2 by omega))
      (h2.trans_le (mq.monotone (Fin.zero_le j)))
  have qmax (i : Fin 3) : q i < n :=
    lt_of_le_of_lt (mq.monotone (show i ≤ 2 by omega)) h3
  have nsq : n < p 0 ^ 2 := by
    exact_mod_cast (Real.sqrt_lt (by positivity) (by positivity)).mp h1
  have p2 (i : Fin 3) : 2 < p i := by
    have := (hp 0).two_le
    have := mp (by decide : (0 : Fin 3) < 2)
    have := mq (by decide : (0 : Fin 3) < 2)
    have := pmin i
    by_contra! e
    have ee : p 0 = 2 := by omega
    rw [ee] at nsq
    omega
  have nod : ¬2 ∣ Q := avoid Nat.prime_two q hq fun i => (p2 0).trans (pq 0 i)
  have small : b*(4*P) < Q := by
    apply lt_of_le_of_ne (Nat.div_mul_le_self _ _)
    intro e
    apply nod
    rw [← e]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _) _
  have val {r : ℕ} (hr : r.Prime) (lo : p 0 ≤ r) (hi : r < n) :
      (Nat.lcmUpto n).factorization r = 1 := by
    rw [Nat.factorization_lcmUpto n hr]
    exact Nat.log_eq_of_pow_le_of_lt_pow (by simpa using hi.le)
      (nsq.trans_le (Nat.pow_le_pow_left lo 2))
  obtain ⟨y,hy,ey,dy⟩ := take3 (Nat.lcmUpto_pos n) q hq mq
    (fun i => val (hq i) (pq 0 i).le (qmax i))
  change Nat.lcmUpto n = Q*y at ey
  have v2 : y.factorization 2 = Nat.log 2 n := by
    rw [← unchanged hQ hy nod, ← ey, Nat.factorization_lcmUpto n Nat.prime_two]
  have vp (i : Fin 3) : (4*y).factorization (p i) = 1 := by
    rw [unchanged (by decide : 0 < 4) hy (not4 (hp i) (p2 i).ne'),
      ← unchanged hQ hy (avoid (hp i) q hq (pq i)), ← ey]
    exact val (hp i) (pmin i) ((pq i 2).trans h3)
  have du : G*D y ≤ D (P*(4*y)) := by
    unfold P G
    rw [put3 (by positivity) p hp mp vp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (add4 hn hy v2) hR.le
  refine ⟨P*(4*y)*b, by positivity, ?_, ?_,
    finishD hP hQ hy ey hG dy du H hb⟩
  · rw [ey,show P*(4*y)*b = b*(4*P)*y by ring]
    exact Nat.mul_lt_mul_of_pos_right small hy
  · intro s hs
    obtain ⟨pr,ne,np,nq,nb⟩ := fixed s hs
    rw [ey,mul_comm _ b,unchanged hb (by positivity) nb,
      unchanged hP (by positivity) np, unchanged (by decide : 0 < 4) hy (not4 pr ne),
      unchanged hQ hy nq]

#print axioms deliver
