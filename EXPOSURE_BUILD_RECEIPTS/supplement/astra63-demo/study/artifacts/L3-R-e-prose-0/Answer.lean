import Mathlib
open ArithmeticFunction
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1600000

def abund (x : ℕ) : ℝ := (sigma 1 x : ℝ) / x

lemma apos {x : ℕ} (hx : 0 < x) : 0 < abund x :=
  div_pos (by exact_mod_cast sigma_pos 1 x hx.ne') (by exact_mod_cast hx)

lemma amul {x y : ℕ} (hc : Nat.Coprime x y) :
    abund (x*y) = abund x * abund y := by
  unfold abund
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  push_cast
  ring

lemma astep {p x : ℕ} (hp : Nat.Prime p) (hx : 0 < x) (k : ℕ) :
    abund (p^k*x) = abund (p^(k+x.factorization p)) / abund (p^x.factorization p) * abund x := by
  let e := x.factorization p
  let y := x / p^e
  have hy : Nat.Coprime p y := Nat.coprime_ordCompl hp hx.ne'
  have he : p^e*y = x := Nat.mul_div_cancel' (Nat.ordProj_dvd x p)
  have ha : ∀ i : ℕ, abund (p^i*y) = abund (p^i) * abund y :=
    fun i => amul (hy.pow_left i)
  have hp' := apos (pow_pos hp.pos e)
  change _ = abund (p^(k+e)) / abund (p^e) * abund x
  rw [show p^k*x = p^(k+e)*y by rw [pow_add, mul_assoc, he], ha,
    show abund x = _ from he ▸ ha e]
  field_simp

lemma age {u x : ℕ} (hu : 0 < u) (hx : 0 < x) : abund x ≤ abund (u*x) := by
  induction u using Nat.recOnMul generalizing x with
  | zero => omega
  | one => simp
  | mul a b ia ib =>
    rw [mul_assoc]
    have aa : 0 < a := Nat.pos_of_ne_zero (by intro h; simp [h] at hu)
    have bb : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [h] at hu)
    exact (ib bb hx).trans (ia aa (by positivity))
  | prime p hp =>
    have step : abund (p*x) = abund (p^(x.factorization p+1)) / abund (p^x.factorization p) * abund x := by
      simpa [add_comm] using astep hp hx 1
    rw [step]
    apply le_mul_of_one_le_left (apos hx).le
    apply (one_le_div (apos (pow_pos hp.pos _))).2
    generalize x.factorization p = e
    unfold abund
    rw [sigma_apply_prime_pow hp, sigma_apply_prime_pow hp, Finset.sum_range_succ' _ (e+1)]
    simp only [mul_one, pow_zero, pow_succ', ← Finset.mul_sum]
    have := hp.pos
    push_cast
    field_simp
    nlinarith

lemma twoform (e : ℕ) : abund (2^e) = 2 - 1/(2:ℝ)^e := by
  unfold abund
  rw [sigma_apply_prime_pow Nat.prime_two]
  simp only [mul_one, Nat.geomSum_eq (by decide : 2 ≤ 2), Nat.reduceSub, Nat.div_one]
  rw [Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide))]
  push_cast
  rw [pow_succ]
  field_simp

lemma boost {n x : ℕ} (hn : 1 ≤ n) (hx : 0 < x)
    (he : x.factorization 2 = Nat.log 2 n) :
    (1 + 3/(8*(n:ℝ))) * abund x ≤ abund (4*x) := by
  rw [show (4:ℕ) = 2^2 by decide, astep Nat.prime_two hx, he]
  apply mul_le_mul_of_nonneg_right _ (apos hx).le
  apply (le_div_iff₀ (apos (pow_pos (by decide : 0 < 2) _))).2
  rw [twoform, twoform, pow_add]
  have hh : (2:ℝ)^Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  field_simp
  linarith

lemma at0 {p x : ℕ} (hp : Nat.Prime p) (hx : 0 < x) (he : x.factorization p = 0) :
    abund (p*x) = (1+1/(p:ℝ))*abund x := by
  have h := astep hp hx 1
  rw [pow_one, he] at h
  rw [h]
  congr 1
  unfold abund
  rw [sigma_apply_prime_pow hp, sigma_apply_prime_pow hp]
  have := hp.pos
  norm_num [Finset.sum_range_succ]
  field_simp
  ring

lemma at1 {p x : ℕ} (hp : Nat.Prime p) (hx : 0 < x) (he : x.factorization p = 1) :
    abund (p*x) = (1+1/((p:ℝ)*(p+1)))*abund x := by
  have h := astep hp hx 1
  rw [pow_one, he] at h
  rw [h]
  congr 1
  unfold abund
  rw [sigma_apply_prime_pow hp, sigma_apply_prime_pow hp]
  have := hp.pos
  norm_num [Finset.sum_range_succ]
  field_simp
  ring

abbrev I3 := Fin 3
lemma fprod (p : I3 → ℕ) (hp : ∀ i, Nat.Prime (p i)) (mp : StrictMono p)
    (t : Finset I3) (i : I3) :
    (∏ j ∈ t, p j).factorization (p i) = if i ∈ t then 1 else 0 := by
  rw [Nat.factorization_prod (fun j _ => (hp j).ne_zero), Finsupp.finsetSum_apply]
  simp [fun j => (hp j).factorization, Finsupp.single_apply, mp.injective.eq_iff]

lemma changeprod (p : I3 → ℕ) (hp : ∀ i, Nat.Prime (p i)) (mp : StrictMono p)
    (x : ℕ) (hx : 0 < x) (e : ℕ) (he : ∀ i, x.factorization (p i) = e)
    (a : I3 → ℝ)
    (step : ∀ i y, 0 < y → Nat.factorization y (p i) = e →
      abund (p i*y) = a i * abund y) (t : Finset I3) :
    abund ((∏ j ∈ t, p j)*x) = (∏ j ∈ t, a j)*abund x := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have ht := Finset.prod_pos (s := t) (f := p) (fun j _ => (hp j).pos)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_assoc,
      step i _ (by positivity), ih, mul_assoc]
    rw [Nat.factorization_mul ht.ne' hx.ne', Finsupp.add_apply, he, fprod p hp mp]
    simp [hi]

lemma fother (p : I3 → ℕ) (hp : ∀ i, Nat.Prime (p i)) (s : ℕ)
    (hs : ∀ i, p i ≠ s) : (∏ i, p i).factorization s = 0 := by
  rw [Nat.factorization_prod (fun j _ => (hp j).ne_zero), Finsupp.finsetSum_apply]
  simp [fun j => (hp j).factorization, hs]

lemma conclude {x Q D u : ℕ} (hx : 0 < x) (hq : 0 < Q) (hd : 0 < D)
    (hu : u = Q / D) (up : 0 < u)
    (a b c : ℝ) (ha : 0 < a) 
    (h : c*b ≤ a*(1-(D:ℝ)/Q))
    (eq : abund (Q*x) = b * abund x)
    (gain : a * abund x ≤ abund (u*(D*x))) :
    c * (sigma 1 (Q*x) : ℝ) < (sigma 1 (u*(D*x)) : ℝ) := by
  have bound : (1-(D:ℝ)/Q) * Q < u*D := by
    have h' : (Q:ℝ) < D * ((u:ℝ)+1) := by
      rw [hu]
      exact_mod_cast Nat.lt_mul_div_succ Q hd
    rw [sub_mul, div_mul_cancel₀ _ (by positivity)]
    linarith
  have id : ∀ y : ℕ, 0 < y → (sigma 1 y : ℝ) = abund y * y :=
    fun y hy => (div_mul_cancel₀ _ (by positivity : (y:ℝ) ≠ 0)).symm
  rw [id _ (by positivity), id (u*(D*x)) (by positivity), eq]
  push_cast
  have ax := apos hx
  calc
    _ = (c*b) * (abund x * (Q*x)) := by ring
    _ ≤ a*(1-(D:ℝ)/Q) * (abund x * (Q*x)) := by gcongr
    _ = a * abund x * ((1-(D:ℝ)/Q)*Q) * x := by ring
    _ < a * abund x * ((u:ℝ)*D) * x := by gcongr
    _ = a * abund x * ((u:ℝ)*(D*x)) := by ring
    _ ≤ _ := by gcongr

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
  let D := 4*P
  let u := Q/D
  let a := ∏ i, (1 + (1:ℝ)/(p i * (p i + 1)))
  let b := ∏ i, (1 + (1:ℝ)/q i)
  have pp : 0 < P := Finset.prod_pos fun i _ => (hp i).pos
  have qp : 0 < Q := Finset.prod_pos fun i _ => (hq i).pos
  have dp : 0 < D := by unfold D; positivity
  have ap : 0 < a := Finset.prod_pos fun i _ => by have := (hp i).pos; positivity
  have bp : 0 < b := Finset.prod_pos fun i _ => by have := (hq i).pos; positivity
  have hh : (1 + g/n)*b ≤ a*(1+3/(8*(n:ℝ)))*(1-(D:ℝ)/Q) := by
    unfold D P Q
    push_cast
    exact h
  have da : 0 < a*(1+3/(8*(n:ℝ))) := by positivity
  have hdq : D < Q := by
    have hb : 0 < (1 + g/n)*b := by positivity
    have : 0 < 1-(D:ℝ)/Q := pos_of_mul_pos_right (hb.trans_le hh) da.le
    exact_mod_cast (div_lt_one (by positivity : (0:ℝ) < Q)).mp (by linarith : (D:ℝ)/Q < 1)
  have up : 0 < u := Nat.div_pos hdq.le dp
  have pmin (i : Fin 3) : p 0 ≤ p i := mp.monotone (Fin.zero_le i)
  have qmax (i : Fin 3) : q i ≤ q 2 := mq.monotone (Fin.le_last i)
  have sep (i j : Fin 3) : p i < q j :=
    lt_of_le_of_lt (mp.monotone (Fin.le_last i))
      (h2.trans_le (mq.monotone (Fin.zero_le j)))
  have ns : n < p 0 * p 0 := by
    have := (Real.sqrt_lt (by positivity : (0:ℝ) ≤ n) (by positivity : (0:ℝ) ≤ p 0)).mp h1
    rw [sq] at this
    exact_mod_cast this
  have pbig (i : Fin 3) : 2 < p i := by
    have := (hp 0).two_le
    have := sep 0 2
    have := pmin i
    by_contra! hle
    have e : p 0 = 2 := by omega
    rw [e] at ns
    omega
  have qbig (i : Fin 3) : 2 < q i := (pbig 0).trans (sep 0 i)
  have lf (r : ℕ) (hr : Nat.Prime r) (hl : p 0 ≤ r) (hu : r ≤ n) :
      n.lcmUpto.factorization r = 1 := by
    rw [Nat.factorization_lcmUpto n hr, Nat.log_eq_one_iff]
    exact ⟨ns.trans_le (Nat.mul_le_mul hl hl), hr.one_lt, hu⟩
  have lq (i : Fin 3) : n.lcmUpto.factorization (q i) = 1 :=
    lf _ (hq i) (sep 0 i).le ((qmax i).trans h3.le)
  have fq (i : Fin 3) : Q.factorization (q i) = 1 := by
    simpa using fprod q hq mq Finset.univ i
  have f2 : Q.factorization 2 = 0 := fother q hq _ fun i => (qbig i).ne'
  have lpos := Nat.lcmUpto_pos n
  have dvd : Q ∣ n.lcmUpto := by
    apply (Nat.factorization_le_iff_dvd qp.ne' lpos.ne').mp
    intro s
    by_cases hs : ∃ i, q i = s
    · obtain ⟨i,rfl⟩ := hs
      rw [fq, lq]
    · rw [show Q.factorization s = 0 from fother q hq _ (not_exists.mp hs)]
      exact Nat.zero_le _
  obtain ⟨x, ex⟩ := dvd
  have xp : 0 < x := Nat.pos_of_ne_zero (by intro h0; rw [ex,h0,mul_zero] at lpos; omega)
  have split (s : ℕ) : n.lcmUpto.factorization s = Q.factorization s + x.factorization s := by
    rw [ex, Nat.factorization_mul qp.ne' xp.ne', Finsupp.add_apply]
  have xq (i : Fin 3) : x.factorization (q i) = 0 := by
    have := split (q i)
    rw [lq,fq] at this
    omega
  have px (i : Fin 3) : x.factorization (p i) = 1 := by
    have := split (p i)
    rw [lf _ (hp i) (pmin i) ((sep i 2).le.trans h3.le),
      show Q.factorization (p i) = 0 from fother q hq _ (fun j => (sep i j).ne')] at this
    omega
  have e2 : (P*x).factorization 2 = Nat.log 2 n := by
    have := split 2
    rw [Nat.factorization_lcmUpto n Nat.prime_two, f2, zero_add] at this
    rw [Nat.factorization_mul pp.ne' xp.ne', Finsupp.add_apply,
      show P.factorization 2 = 0 from fother p hp _ (fun i => (pbig i).ne'), zero_add, this]
  have nd : ¬ D ∣ Q := by
    intro hdiv
    have d2 : 2 ∣ Q := dvd_trans (show 2 ∣ 4*P from dvd_mul_of_dvd_left (by decide) P) hdiv
    exact (Nat.factorization_eq_zero_iff Q 2).mp f2 |>.elim
      (fun hn => hn Nat.prime_two) (fun hh => hh.elim (· d2) qp.ne')
  refine ⟨u*(D*x), by positivity, ?_, ?_, ?_⟩
  · rw [ex, ← mul_assoc, mul_comm u]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_div_lt_iff_not_dvd.mpr nd) xp
  · intro s hs
    obtain ⟨pr, ne, np, nq, nu⟩ := fixed s hs
    have n4 : ¬ s ∣ 4 := by
      intro hd
      have := pr.dvd_of_dvd_pow (show s ∣ 2^2 from hd)
      exact ne (((Nat.dvd_prime Nat.prime_two).mp this).resolve_left pr.ne_one)
    have sn : ¬ s ∣ D := fun hd => (pr.dvd_mul.mp hd).elim n4 np
    rw [split, Nat.factorization_mul up.ne' (mul_pos dp xp).ne',
      Nat.factorization_mul dp.ne' xp.ne', Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (show ¬s ∣ u from nu),
      Nat.factorization_eq_zero_of_not_dvd sn, Nat.factorization_eq_zero_of_not_dvd nq, zero_add]
  · rw [ex]
    apply conclude xp qp dp rfl up _ _ _ da hh
    · exact changeprod q hq mq x xp 0 xq _ (fun i _ => at0 (hq i)) Finset.univ
    · apply le_trans _ (age up (mul_pos dp xp))
      unfold D
      rw [mul_assoc 4, mul_comm a, mul_assoc]
      have ea : abund (P*x) = a * abund x :=
        changeprod p hp mp x xp 1 px _ (fun i _ => at1 (hp i)) Finset.univ
      rw [← ea]
      exact boost hn (mul_pos pp xp) e2

#print axioms deliver
