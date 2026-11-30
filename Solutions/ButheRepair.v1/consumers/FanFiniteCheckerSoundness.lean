/-
Copyright (c) 2026 Hyunsik Chae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hyunsik Chae
-/
import FanFiniteCheckerDefinitions
set_option maxRecDepth 1000000

/-! Soundness of the small-prime integer postprocessor for the actual source epsilon sum. -/
namespace ButheRepair.FanPomerance.Finite
open Real Finset SourceWords

structure ValidWord (r : PrimeWord) : Prop where
  prime : r.p.Prime
  bound : r.p ≤ 10000
  modelWord : r.word = RHFrontier.FinitePsiPV.Model.logLower r.p
  sourceWord : SourceLogWord r.p r.word
  high : r.inverseHigh = invHigh r.word
  low : r.inverseLow = invLow (r.word+896)
  weight : r.weight = upperWeight r.p

 def upperBand (q r : Nat) : Nat := ∑ p ∈ (Nat.primesLE r).filter (q ≤ ·), upperWeight p

 theorem rowOK_sound {r : PrimeWord} (h : rowOK r = true) : ValidWord r := by
  have hc : r.p.Prime ∧ r.p ≤ 10000 ∧
      r.word = RHFrontier.FinitePsiPV.Model.logLower r.p ∧
      r.inverseHigh = invHigh r.word ∧ r.inverseLow = invLow (r.word+896) ∧
      r.weight = invHigh (r.p*r.word) := of_decide_eq_true h
  rcases hc with ⟨hp,hP,hw,hi,lo,wt⟩
  refine ⟨hp,hP,hw,?_,hi,lo,?_⟩
  · rw [hw]
    exact source_log_word hp (by omega)
  · simpa [upperWeight, hw] using wt

 theorem prefixValue_correct (xs : List PrimeWord)
    (valid : ∀ r ∈ xs, ValidWord r)
    (coverage : xs.map (·.p) = (Nat.primesLE 10000).toList)
    {n : Nat} (hn : n ≤ 10000) : prefixValue xs n = upperPrefix n := by
  have heq : (xs.map (fun r => if r.p ≤ n then r.weight else 0)) =
      (xs.map (·.p)).map (fun p => if p ≤ n then upperWeight p else 0) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro r hr
    rw [(valid r hr).weight]
    rfl
  have hfilter : (Nat.primesLE 10000).filter (· ≤ n) = Nat.primesLE n := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE]
    constructor
    · intro h
      exact ⟨h.2,h.1.2⟩
    · intro h
      exact ⟨⟨h.1.trans hn,h.2⟩,h.1⟩
  unfold prefixValue upperPrefix
  rw [heq, coverage, Finset.sum_map_toList, ← Finset.sum_filter, hfilter]

 theorem upperBand_identity {q r : Nat} (hq : q.Prime) (hqr : q ≤ r) :
    (upperBand q r : ℝ) = (upperPrefix r : ℝ) + (upperWeight q : ℝ) - (upperPrefix q : ℝ) := by
  have hsub : Nat.primesLE q ⊆ Nat.primesLE r := by
    intro p hp
    simp only [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans hqr, hp.2⟩
  have hset : (Nat.primesLE r).filter (q ≤ ·) =
      insert q (Nat.primesLE r \ Nat.primesLE q) := by
    ext p
    by_cases eq : p = q
    · subst p
      simp [Nat.mem_primesLE, hq, hqr]
    · by_cases prime : p.Prime
      · simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_sdiff,
          Nat.mem_primesLE, prime, and_true, eq, false_or]
        omega
      · simp [Nat.mem_primesLE, eq, prime]
  have hnot : q ∉ Nat.primesLE r \ Nat.primesLE q := by
    simp [Nat.mem_primesLE, hq]
  have hband : upperBand q r = upperWeight q +
      ∑ p ∈ Nat.primesLE r \ Nat.primesLE q, upperWeight p := by
    rw [upperBand, hset, Finset.sum_insert hnot]
  have hN := Finset.sum_sdiff (f := upperWeight) hsub
  have hR : ((∑ p ∈ Nat.primesLE r \ Nat.primesLE q, upperWeight p : Nat) : ℝ) +
      (upperPrefix q : ℝ) = (upperPrefix r : ℝ) := by
    exact_mod_cast hN
  rw [hband]
  push_cast at hR ⊢
  linarith

 theorem weighted_sum_upper {q r : Nat} (hr : r ≤ 12000) :
    (∑ p ∈ (Nat.primesLE r).filter (q ≤ ·), 1 / ((p : ℝ) * Real.log p)) ≤
      (upperBand q r : ℝ) / (scale : ℝ) := by
  unfold upperBand
  rw [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro p hp
  have hprime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
  have hbound : p ≤ 12000 :=
    (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).1.trans hr
  simpa [upperWeight] using
    source_weight_high hprime hbound (source_log_word hprime hbound)

 theorem pairOK_sound {q r : PrimeWord} (vq : ValidWord q) (vr : ValidWord r)
    (pq : q.prefixSum = upperPrefix q.p) (pr : r.prefixSum = upperPrefix r.p)
    (hqr : q.p < r.p) (hpow : r.p^3 ≤ q.p^4) (check : pairOK q r = true) :
    epsilonAt q.p r.p * Real.log q.p ≤ (1 / 103 : ℝ) := by
  have hqP : q.p ≤ 12000 := vq.bound.trans (by decide)
  have hrP : r.p ≤ 12000 := vr.bound.trans (by decide)
  have hlo := source_inverse_low vq.prime hqP vq.sourceWord
  rw [← vq.low] at hlo
  have hhi := source_inverse_high vr.prime hrP vr.sourceWord
  rw [← vr.high] at hhi
  have hsum := weighted_sum_upper (q := q.p) hrP
  have hband := upperBand_identity vq.prime hqr.le
  rw [← pr, ← pq, ← vq.weight] at hband
  rw [hband] at hsum
  let total := r.inverseHigh+r.prefixSum+q.weight
  let base := q.inverseLow+q.prefixSum
  have htrunc := real_sub_le_nat_sub total base
  have hdiv := div_le_div_of_nonneg_right htrunc
    (show (0 : ℝ) ≤ scale by norm_num [scale])
  dsimp [total,base] at hdiv
  push_cast at hdiv
  have hE : epsilonAt q.p r.p ≤ ((total-base : Nat) : ℝ) / (scale : ℝ) := by
    dsimp only [total,base]
    unfold epsilonAt
    norm_num [scale, neg_div, one_div] at hlo hhi hsum hdiv ⊢
    linarith
  have condition : q.p < r.p ∧ r.p^3 ≤ q.p^4 := ⟨hqr,hpow⟩
  have hc : (r.inverseHigh+r.prefixSum+q.weight-(q.inverseLow+q.prefixSum)) *
      (q.word+896) * 103 ≤ scale^2 := by
    simpa only [pairOK, if_pos condition, decide_eq_true_eq] using check
  exact factor_check_sound vq.prime hqP vq.sourceWord hE hc

 theorem record_exists (xs : List PrimeWord)
    (coverage : xs.map (·.p) = (Nat.primesLE 10000).toList)
    {p : Nat} (hp : p.Prime) (hP : p ≤ 10000) : ∃ r ∈ xs, r.p = p := by
  have hm : p ∈ xs.map (·.p) := by
    rw [coverage]
    simpa only [Finset.mem_toList, Nat.mem_primesLE] using And.intro hP hp
  simpa only [List.mem_map] using hm

 theorem admissible_r_bound {q r : Nat} (hq : q < 1000) (hpow : r^3 ≤ q^4) :
    r < 10000 := by
  by_contra hn
  have hR : 10000 ≤ r := by omega
  have hq999 : q ≤ 999 := by omega
  have hl := Nat.pow_le_pow_left hR 3
  have hu := Nat.pow_le_pow_left hq999 4
  norm_num at hl hu
  omega

 theorem small_epsilon_from_checked_table (xs : List PrimeWord)
    (words : xs.all rowOK = true) (prefixes : xs.all (prefixOK xs) = true)
    (pairs : xs.all (selectedOK xs) = true)
    (coverage : xs.map (·.p) = (Nat.primesLE 10000).toList)
    {q r : Nat} (hq : q.Prime) (hr : r.Prime) (hqlo : 241 ≤ q) (hqhi : q < 1000)
    (hqr : q < r) (hpow : r^3 ≤ q^4) :
    epsilonAt q r * Real.log q ≤ (1 / 103 : ℝ) := by
  have valid : ∀ s ∈ xs, ValidWord s := fun s hs =>
    rowOK_sound ((List.all_eq_true.mp words) s hs)
  obtain ⟨Q,hQ,eQ⟩ := record_exists xs coverage hq (by omega)
  have hrBound : r ≤ 10000 := (admissible_r_bound hqhi hpow).le
  obtain ⟨R,hR,eR⟩ := record_exists xs coverage hr hrBound
  have qp : Q.prefixSum = upperPrefix Q.p := by
    have hc : Q.prefixSum = prefixValue xs Q.p :=
      of_decide_eq_true ((List.all_eq_true.mp prefixes) Q hQ)
    exact hc.trans (prefixValue_correct xs valid coverage (valid Q hQ).bound)
  have rp : R.prefixSum = upperPrefix R.p := by
    have hc : R.prefixSum = prefixValue xs R.p :=
      of_decide_eq_true ((List.all_eq_true.mp prefixes) R hR)
    exact hc.trans (prefixValue_correct xs valid coverage (valid R hR).bound)
  have selected := (List.all_eq_true.mp pairs) Q hQ
  have range : 241 ≤ Q.p ∧ Q.p < 1000 := by omega
  have allR : xs.all (pairOK Q) = true := by
    simpa only [selectedOK, if_pos range] using selected
  have checked := (List.all_eq_true.mp allR) R hR
  have h := pairOK_sound (valid Q hQ) (valid R hR) qp rp
    (by omega) (by simpa only [eQ,eR] using hpow) checked
  simpa only [eQ,eR] using h

 theorem epsilon_factor_nonneg {q r : Nat} (hq : q.Prime) (hr : r.Prime) :
    0 ≤ 1 + epsilonAt q r * Real.log q := by
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hlr : 0 < Real.log r := Real.log_pos (by exact_mod_cast hr.one_lt)
  have hs : 0 ≤ (∑ p ∈ (Nat.primesLE r).filter (q ≤ ·),
      1 / ((p : ℝ) * Real.log p)) := by
    apply Finset.sum_nonneg
    intro p hp
    have hprime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hprime.one_lt)
    positivity
  have heq : 1 + epsilonAt q r * Real.log q = Real.log q / Real.log r +
      (∑ p ∈ (Nat.primesLE r).filter (q ≤ ·), 1 / ((p : ℝ) * Real.log p)) *
        Real.log q := by
    unfold epsilonAt
    field_simp
    <;> ring
  rw [heq]
  exact add_nonneg (div_nonneg hlq.le hlr.le) (mul_nonneg hs hlq.le)

 theorem small_equation23_from_checked_table (xs : List PrimeWord)
    (words : xs.all rowOK = true) (prefixes : xs.all (prefixOK xs) = true)
    (pairs : xs.all (selectedOK xs) = true)
    (coverage : xs.map (·.p) = (Nat.primesLE 10000).toList)
    {q r : Nat} (hq : q.Prime) (hr : r.Prime) (hqlo : 241 ≤ q) (hqhi : q < 1000)
    (hqr : q < r) (hpow : r^3 ≤ q^4) :
    baseCoefficient * (1 + epsilonAt q r * Real.log q)^5 < finalCoefficient := by
  have he := small_epsilon_from_checked_table xs words prefixes pairs coverage
    hq hr hqlo hqhi hqr hpow
  apply equation_23_from_factor (epsilon_factor_nonneg hq hr)
  unfold factorCap
  linarith

/-- Exact real endpoint conversion, not a floating-point approximation to q^(4/3). -/
 theorem admissible_real_endpoint_iff {q r : Nat} :
    (r : ℝ) ≤ (q : ℝ) ^ (4 / 3 : ℝ) ↔ r^3 ≤ q^4 := by
  have hcube : ((q : ℝ) ^ (4 / 3 : ℝ)) ^ (3 : Nat) = (q : ℝ) ^ (4 : Nat) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
    norm_num
  have heq := pow_le_pow_iff_left₀ (Nat.cast_nonneg r : (0 : ℝ) ≤ _)
    (Real.rpow_nonneg (Nat.cast_nonneg q) (4 / 3 : ℝ)) (show (3 : Nat) ≠ 0 by decide)
  rw [hcube] at heq
  constructor
  · intro h
    have hc := heq.mpr h
    exact_mod_cast hc
  · intro h
    apply heq.mp
    exact_mod_cast h

/-- The largest prime endpoint can equal q, although the paper displays a strict-pair max. -/
 theorem diagonal_epsilon_factor {q : Nat} (hq : q.Prime) :
    epsilonAt q q * Real.log q = 1 / (q : ℝ) := by
  have hset : (Nat.primesLE q).filter (q ≤ ·) = {q} := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_singleton]
    constructor
    · intro h
      exact Nat.le_antisymm h.1.1 h.2
    · intro eq
      subst p
      exact ⟨⟨le_rfl,hq⟩,le_rfl⟩
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
  unfold epsilonAt
  rw [hset, Finset.sum_singleton]
  field_simp
  <;> ring

 theorem diagonal_factor_cap {q : Nat} (hq : q.Prime) (hlo : 241 ≤ q) :
    epsilonAt q q * Real.log q ≤ (1 / 241 : ℝ) ∧
      epsilonAt q q * Real.log q < (1 / 103 : ℝ) := by
  rw [diagonal_epsilon_factor hq]
  have hqR : (241 : ℝ) ≤ q := by exact_mod_cast hlo
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  constructor
  · apply (div_le_iff₀ hqpos).2
    nlinarith
  · apply (div_lt_iff₀ hqpos).2
    nlinarith

 theorem small_epsilon_including_diagonal (xs : List PrimeWord)
    (words : xs.all rowOK = true) (prefixes : xs.all (prefixOK xs) = true)
    (pairs : xs.all (selectedOK xs) = true)
    (coverage : xs.map (·.p) = (Nat.primesLE 10000).toList)
    {q r : Nat} (hq : q.Prime) (hr : r.Prime) (hqlo : 241 ≤ q) (hqhi : q < 1000)
    (hqr : q ≤ r) (hpow : r^3 ≤ q^4) :
    epsilonAt q r * Real.log q ≤ (1 / 103 : ℝ) := by
  by_cases same : q = r
  · subst r
    exact (diagonal_factor_cap hq hqlo).2.le
  · exact small_epsilon_from_checked_table xs words prefixes pairs coverage
      hq hr hqlo hqhi (by omega) hpow

 theorem small_equation23_including_diagonal (xs : List PrimeWord)
    (words : xs.all rowOK = true) (prefixes : xs.all (prefixOK xs) = true)
    (pairs : xs.all (selectedOK xs) = true)
    (coverage : xs.map (·.p) = (Nat.primesLE 10000).toList)
    {q r : Nat} (hq : q.Prime) (hr : r.Prime) (hqlo : 241 ≤ q) (hqhi : q < 1000)
    (hqr : q ≤ r) (hpow : r^3 ≤ q^4) :
    baseCoefficient * (1 + epsilonAt q r * Real.log q)^5 < finalCoefficient := by
  have h := small_epsilon_including_diagonal xs words prefixes pairs coverage
    hq hr hqlo hqhi hqr hpow
  apply equation_23_from_factor (epsilon_factor_nonneg hq hr)
  unfold factorCap
  linarith

 theorem small_equation23_real_endpoints (xs : List PrimeWord)
    (words : xs.all rowOK = true) (prefixes : xs.all (prefixOK xs) = true)
    (pairs : xs.all (selectedOK xs) = true)
    (coverage : xs.map (·.p) = (Nat.primesLE 10000).toList)
    {q r : Nat} (hq : q.Prime) (hr : r.Prime) (hqlo : 241 ≤ q) (hqhi : q < 1000)
    (hqr : q ≤ r) (hrange : (r : ℝ) ≤ (q : ℝ) ^ (4 / 3 : ℝ)) :
    baseCoefficient * (1 + epsilonAt q r * Real.log q)^5 < finalCoefficient := by
  exact small_equation23_including_diagonal xs words prefixes pairs coverage
    hq hr hqlo hqhi hqr (admissible_real_endpoint_iff.mp hrange)

end ButheRepair.FanPomerance.Finite
