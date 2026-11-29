/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Real.Pi.Bounds

set_option linter.unnecessarySeqFocus false

open Real Nat Finset
open scoped BigOperators
namespace SignedTheta

noncomputable def root (x : ℝ) (k : ℕ) : ℝ := x ^ ((k : ℝ)⁻¹)
noncomputable def b (x : ℝ) (k : ℕ) := Chebyshev.theta (root x k)
noncomputable def block (x : ℝ) (n : ℕ) := b x (6*n-1) - b x (6*n) + b x (6*n+1)

theorem root_antitone {x : ℝ} (hx : 1 ≤ x) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    root x n ≤ root x m := by
  apply Real.rpow_le_rpow_of_exponent_le hx
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  exact inv_anti₀ hm' (by exact_mod_cast hmn)

theorem b_antitone {x : ℝ} (hx : 1 ≤ x) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    b x n ≤ b x m :=
  Chebyshev.theta_mono (root_antitone hx hm hmn)

theorem psi_pow_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) {N : ℕ}
    (hN : ⌊log (root x n) / Real.log 2⌋₊ ≤ N) :
    Chebyshev.psi (root x n) = ∑ k ∈ Icc 1 N, b x (n * k) := by
  rw [Chebyshev.psi_eq_sum_theta' (show 0 ≤ root x n from Real.rpow_nonneg hx _) hN]
  simp_rw [one_div, b, root, cast_mul, mul_inv_rev, mul_comm, ← rpow_mul hx]

theorem sum_b_eq (x : ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 (1 + 6 * N), b x n =
      b x 1 + (∑ n ∈ Icc 1 (3 * N), b x (2 * n)) +
        (∑ n ∈ Icc 1 (2 * N), b x (3 * n)) +
        (∑ n ∈ Icc 1 N, block x n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 1 + 6 * (N + 1) = (1 + 6 * N) + 1 + 1 + 1 + 1 + 1 + 1 by ring,
      show 3 * (N + 1) = 3 * N + 1 + 1 + 1 by ring,
      show 2 * (N + 1) = 2 * N + 1 + 1 by ring]
    simp only [le_add_iff_nonneg_left, _root_.zero_le, sum_Icc_succ_top, ih, block]
    rw [show 6 * (N + 1) - 1 = 6 * N + 5 by omega]
    ring_nf

/-- First-block correction to both Costa--Pereira inequalities. -/
theorem corrected_CP {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi (root x 2) + Chebyshev.psi (root x 3) +
      Chebyshev.psi (root x 7) + (b x 5 - b x 6) ≤ Chebyshev.psi x - Chebyshev.theta x ∧
    Chebyshev.psi x - Chebyshev.theta x ≤
      Chebyshev.psi (root x 2) + Chebyshev.psi (root x 3) +
      Chebyshev.psi (root x 5) - (b x 6 - b x 7) := by
  have hx0 : 0 ≤ x := by linarith
  let N := 1 + (⌊log (root x 1) / Real.log 2⌋₊ + ⌊log (root x 2) / Real.log 2⌋₊ +
    ⌊log (root x 3) / Real.log 2⌋₊ + ⌊log (root x 5) / Real.log 2⌋₊ + ⌊log (root x 7) / Real.log 2⌋₊)
  have hN : 1 ≤ N := by unfold N; omega
  have e := psi_pow_eq hx0 1 (N := 1 + 6*N) (by dsimp [N]; omega)
  have e2 := psi_pow_eq hx0 2 (N := 3*N) (by dsimp [N]; omega)
  have e3 := psi_pow_eq hx0 3 (N := 2*N) (by dsimp [N]; omega)
  have e5 := psi_pow_eq hx0 5 (N := N) (by dsimp [N]; omega)
  have e7 := psi_pow_eq hx0 7 (N := N) (by dsimp [N]; omega)
  simp only [one_mul] at e
  rw [sum_b_eq, ← e2, ← e3] at e
  have e1 : root x 1 = x := by simp [root]
  rw [e1, show b x 1 = Chebyshev.theta x by simp [b, e1]] at e
  have hUpper : (∑ n ∈ Icc 2 N, block x n) ≤ ∑ n ∈ Icc 2 N, b x (5*n) := by
    apply sum_le_sum
    intro n hn
    have hn' := (mem_Icc.mp hn).1
    unfold block
    linarith [b_antitone hx (m := 6*n) (n := 6*n+1) (by omega) (by omega),
      b_antitone hx (m := 5*n) (n := 6*n-1) (by omega) (by omega)]
  have hLower : (∑ n ∈ Icc 2 N, b x (7*n)) ≤ ∑ n ∈ Icc 2 N, block x n := by
    apply sum_le_sum
    intro n hn
    have hn' := (mem_Icc.mp hn).1
    unfold block
    linarith [b_antitone hx (m := 6*n-1) (n := 6*n) (by omega) (by omega),
      b_antitone hx (m := 6*n+1) (n := 7*n) (by omega) (by omega)]
  rw [← add_sum_Ioc_eq_sum_Icc hN] at e e5 e7
  have hsets : Ioc 1 N = Icc 2 N := by ext k; simp; omega
  simp only [hsets, mul_one] at e e5 e7
  have eB : block x 1 = b x 5 - b x 6 + b x 7 := by norm_num [block]
  rw [eB] at e
  constructor <;> linarith

def ButhePsi : Prop :=
  ∀ (x : ℝ), 11 < x → x ≤ 10 ^ 19 → |x - Chebyshev.psi x| ≤ 0.94 * √x

def ButheTheta : Prop :=
  (∀ (x : ℝ), 1423 ≤ x → x ≤ 10 ^ 19 → x - Chebyshev.theta x ≤ 39 / 20 * √x) ∧
  ∀ (x : ℝ), 1 ≤ x → x ≤ 10 ^ 19 → 1 / 20 * √x < x - Chebyshev.theta x

noncomputable def closedPrimes (a z : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊z⌋₊) \ (Nat.primesLE ⌊a⌋₊)

noncomputable def openPrimes (a z : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊z⌋₊).filter (fun p => a < (p : ℝ) ∧ (p : ℝ) < z)

theorem theta_diff {a z : ℝ} (haz : a ≤ z) :
    Chebyshev.theta z - Chebyshev.theta a =
      ∑ p ∈ closedPrimes a z, Real.log (p : ℝ) := by
  simp_rw [Chebyshev.theta_eq_sum_primesLE]
  have hsub : Nat.primesLE ⌊a⌋₊ ⊆ Nat.primesLE ⌊z⌋₊ := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.floor_mono haz),
      (Nat.mem_primesLE.mp hp).2⟩
  unfold closedPrimes
  linarith [Finset.sum_sdiff (f := fun p : ℕ => log (p : ℝ)) hsub]

theorem mem_closedPrimes {a z : ℝ} (ha : 0 ≤ a) (haz : a ≤ z) {p : ℕ} :
    p ∈ closedPrimes a z ↔ Nat.Prime p ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ z := by
  have hz : 0 ≤ z := ha.trans haz
  simp only [closedPrimes, Finset.mem_sdiff, Nat.mem_primesLE]
  rw [Nat.le_floor_iff hz, Nat.le_floor_iff ha]
  grind

theorem theta_gap_ge_log {a z : ℝ} (ha : 0 ≤ a) (haz : a ≤ z) {p : ℕ}
    (hp : Nat.Prime p) (hap : a < (p : ℝ)) (hpz : (p : ℝ) ≤ z) :
    log (p : ℝ) ≤ Chebyshev.theta z - Chebyshev.theta a := by
  rw [theta_diff haz]
  apply Finset.single_le_sum (f := fun q : ℕ => Real.log (q : ℝ))
  · intro q hq
    have hqp := ((mem_closedPrimes ha haz).mp hq).1
    exact Real.log_nonneg (by exact_mod_cast hqp.one_lt.le)
  · exact (mem_closedPrimes ha haz).mpr ⟨hp, hap, hpz⟩

theorem closedPrimes_card {a z : ℝ} (haz : a ≤ z) :
    ((closedPrimes a z).card : ℝ) =
      (Nat.primeCounting ⌊z⌋₊ : ℝ) - (Nat.primeCounting ⌊a⌋₊ : ℝ) := by
  have hsub := Nat.primesLE_mono (Nat.floor_mono haz)
  rw [closedPrimes, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  rw [Nat.cast_sub (Finset.card_le_card hsub)]
  simp only [Nat.primesLE_card_eq_primeCounting]

theorem theta_diff_le_card {a z : ℝ} (ha : 0 ≤ a) (haz : a ≤ z) :
    Chebyshev.theta z - Chebyshev.theta a ≤ (closedPrimes a z).card * log z := by
  rw [theta_diff haz]
  calc
    _ ≤ ∑ p ∈ closedPrimes a z, log z := by
      apply Finset.sum_le_sum
      intro p hp
      have h := (mem_closedPrimes ha haz).mp hp
      exact Real.log_le_log (by exact_mod_cast h.1.pos) h.2.2
    _ = _ := by simp

theorem filter_closed_open {a z : ℝ} (ha : 0 ≤ a) (haz : a ≤ z) :
    (closedPrimes a z).filter (fun p : ℕ => (p : ℝ) < z) = openPrimes a z := by
  ext p
  rw [Finset.mem_filter, mem_closedPrimes ha haz]
  simp only [openPrimes, Finset.mem_filter, Nat.mem_primesLE, Nat.le_floor_iff (ha.trans haz)]
  grind

theorem card_open_penalty {a z : ℝ} (ha : 0 ≤ a) (haz : a ≤ z) :
    (closedPrimes a z).card ≤ (openPrimes a z).card + 1 := by
  classical
  let s := closedPrimes a z
  have hbad : (s.filter (fun p : ℕ => ¬ (p : ℝ) < z)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    have hp1 := (Finset.mem_filter.mp hp)
    have hq1 := (Finset.mem_filter.mp hq)
    have ep : (p : ℝ) = z := le_antisymm ((mem_closedPrimes ha haz).mp hp1.1).2.2 (le_of_not_gt hp1.2)
    have eq : (q : ℝ) = z := le_antisymm ((mem_closedPrimes ha haz).mp hq1.1).2.2 (le_of_not_gt hq1.2)
    exact_mod_cast ep.trans eq.symm
  have hsum := Finset.card_filter_add_card_filter_not (s := s) (p := fun p : ℕ => (p : ℝ) < z)
  change (s.filter (fun p : ℕ => (p : ℝ) < z)).card + _ = s.card at hsum
  have he := filter_closed_open ha haz
  change s.filter (fun p : ℕ => (p : ℝ) < z) = openPrimes a z at he
  rw [he] at hsum
  change s.card ≤ _
  omega

theorem theta_diff_le_open_card {a z : ℝ} (ha : 0 ≤ a) (haz : a ≤ z) (hz : 1 < z) :
    Chebyshev.theta z - Chebyshev.theta a ≤ ((openPrimes a z).card + 1) * log z := by
  apply (theta_diff_le_card ha haz).trans
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hz.le)
  exact_mod_cast card_open_penalty ha haz

theorem open_eq_closed_if_no_right_prime {a z : ℝ} (ha : 0 ≤ a) (haz : a ≤ z)
    (hne : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≠ z) :
    openPrimes a z = closedPrimes a z := by
  rw [← filter_closed_open ha haz, Finset.filter_true_of_mem]
  intro p hp
  have h := (mem_closedPrimes ha haz).mp hp
  exact lt_of_le_of_ne h.2.2 (hne p h.1)

theorem root_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ root x k :=
  Real.rpow_nonneg hx _

theorem root_pow {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : k ≠ 0) : (root x k) ^ k = x :=
  Real.rpow_inv_natCast_pow hx hk

theorem lt_root_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {k : ℕ} (hk : 0 < k) :
    y < root x k ↔ y^k < x := by
  have hr := Real.rpow_lt_rpow_iff (z := (k : ℝ)) hy (root_nonneg hx k) (by exact_mod_cast hk)
  simpa only [rpow_natCast, root_pow hx hk.ne'] using hr.symm

theorem root_lt_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {k : ℕ} (hk : 0 < k) :
    root x k < y ↔ x < y^k := by
  have hr := Real.rpow_lt_rpow_iff (z := (k : ℝ)) (root_nonneg hx k) hy (by exact_mod_cast hk)
  simpa only [rpow_natCast, root_pow hx hk.ne'] using hr.symm

theorem le_root_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {k : ℕ} (hk : 0 < k) :
    y ≤ root x k ↔ y^k ≤ x := by
  simpa only [not_lt] using (not_congr (root_lt_iff hx hy hk))

theorem root_le_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {k : ℕ} (hk : 0 < k) :
    root x k ≤ y ↔ x ≤ y^k := by
  simpa only [not_lt] using (not_congr (lt_root_iff hx hy hk))

theorem root_mono {a z : ℝ} (ha : 0 ≤ a) (haz : a ≤ z) (k : ℕ) :
    root a k ≤ root z k :=
  Real.rpow_le_rpow ha haz (by positivity)

theorem root_two (x : ℝ) : root x 2 = √x := by
  rw [Real.sqrt_eq_rpow, root]
  norm_num

/-- If z < 2^(K+1), all base primes at exponents > K are absent. -/
theorem psi_cut {x : ℝ} (hx : 2 ≤ x) {K : ℕ} (hK : x < (2 : ℝ)^(K+1)) :
    Chebyshev.psi x = Chebyshev.theta x + ∑ k ∈ Icc 2 K, b x k := by
  have hx0 : 0 < x := by linarith
  have hl := Real.log_lt_log hx0 hK
  rw [Real.log_pow] at hl
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv := (div_lt_iff₀ h2).mpr hl
  have hf : ⌊Real.log x / Real.log 2⌋₊ < K+1 :=
    (Nat.floor_lt (div_nonneg (Real.log_nonneg (by linarith)) h2.le)).mpr hdiv
  exact Chebyshev.psi_eq_theta_add_sum_theta' (N := K) hx (by omega) |>.trans (by simp [root, b, one_div])

/-- Local exact transfer with no separately estimated prime-power endpoints. -/
theorem theta_diff_eq_psi_diff {a z : ℝ} (ha : 2 ≤ a) (haz : a ≤ z)
    {K : ℕ} (hK : z < (2 : ℝ)^(K+1)) :
    Chebyshev.theta z - Chebyshev.theta a =
      Chebyshev.psi z - Chebyshev.psi a - ∑ k ∈ Icc 2 K, (b z k - b a k) := by
  rw [Finset.sum_sub_distrib]
  linarith [psi_cut ha (haz.trans_lt hK), psi_cut (ha.trans haz) hK]

theorem b_diff_eq_zero_of_no_prime_powers {a z : ℝ} (ha : 0 ≤ a) (haz : a ≤ z)
    {k : ℕ} (hk : 0 < k)
    (hnone : ∀ p : ℕ, Nat.Prime p → a < (p : ℝ)^k → z < (p : ℝ)^k) :
    b z k - b a k = 0 := by
  rw [b, b, theta_diff (root_mono ha haz k)]
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hp, hl, hr⟩ := (mem_closedPrimes (root_nonneg ha k) (root_mono ha haz k)).mp hp
  have hpl : a < (p : ℝ)^k := (root_lt_iff ha (by positivity) hk).mp hl
  have hpr : (p : ℝ)^k ≤ z := (le_root_iff (ha.trans haz) (by positivity) hk).mp hr
  exact (not_lt_of_ge hpr (hnone p hp hpl)).elim

theorem root_step {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hl : z ≤ a + 2 * √a) {k : ℕ} (hk : 2 ≤ k) :
    root z k < root a k + 1 := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  have hq : 0 < (2 : ℝ) / (k : ℝ) := div_pos (by norm_num) hk0
  have hq1 : (2 : ℝ) / (k : ℝ) ≤ 1 := (div_le_iff₀ hk0).mpr (by linarith)
  have hs : √z < √a + 1 := by
    have he : z < (√a + 1)^2 := by nlinarith [Real.sq_sqrt ha]
    by_contra! hn
    nlinarith [Real.sq_sqrt hz, Real.sqrt_nonneg a, Real.sqrt_nonneg z,
      mul_nonneg (show 0 ≤ √z - (√a + 1) by linarith)
        (show 0 ≤ √z + (√a + 1) by positivity)]
  have he (x : ℝ) (hx : 0 ≤ x) : (√x) ^ ((2 : ℝ) / (k : ℝ)) = root x k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx, root]
    congr 1
    ring
  rw [← he z hz, ← he a ha]
  refine (Real.rpow_lt_rpow (Real.sqrt_nonneg _) hs hq).trans_le ?_
  simpa only [Real.one_rpow] using
    Real.rpow_add_le_add_rpow (Real.sqrt_nonneg a) zero_le_one hq.le hq1

theorem closed_card_le_one_of_step {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hstep : v < u + 1) : (closedPrimes u v).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  obtain ⟨_, hp1, hp2⟩ := (mem_closedPrimes hu huv).mp hp
  obtain ⟨_, hq1, hq2⟩ := (mem_closedPrimes hu huv).mp hq
  have h₁ : (p : ℝ) < (q : ℝ) + 1 := by linarith
  have h₂ : (q : ℝ) < (p : ℝ) + 1 := by linarith
  exact le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast h₁))
    (Nat.le_of_lt_succ (by exact_mod_cast h₂))

theorem b_diff_le_log_div {a z : ℝ} (ha : 1 ≤ a) (haz : a ≤ z)
    (hl : z ≤ a + 2 * √a) {k : ℕ} (hk : 2 ≤ k) :
    b z k - b a k ≤ log z / (k : ℝ) := by
  have ha0 : 0 ≤ a := by linarith
  have hz0 := ha0.trans haz
  have hmon := root_mono ha0 haz k
  have h1 : 1 ≤ root z k := by
    exact (le_root_iff hz0 zero_le_one (by omega)).mpr (by simpa using ha.trans haz)
  have hcard := closed_card_le_one_of_step (root_nonneg ha0 k) hmon (root_step ha0 hz0 hl hk)
  have hlog : log (root z k) = log z / (k : ℝ) := by
    unfold root
    rw [Real.log_rpow (by linarith)]
    ring
  rw [← hlog, b, b]
  have hc : ((closedPrimes (root a k) (root z k)).card : ℝ) ≤ 1 := by exact_mod_cast hcard
  have hd := mul_le_mul_of_nonneg_right hc (Real.log_nonneg h1)
  rw [one_mul] at hd
  exact (theta_diff_le_card (root_nonneg ha0 k) hmon).trans hd

theorem harmonic_window {a z : ℝ} (ha : 2 ≤ a) (haz : a ≤ z)
    (hl : z ≤ a + 2 * √a) {K : ℕ} (hK : z < (2 : ℝ)^(K+1)) :
    Chebyshev.theta z - Chebyshev.theta a ≥
      Chebyshev.psi z - Chebyshev.psi a - (∑ k ∈ Icc 2 K, (k : ℝ)⁻¹) * log z := by
  rw [theta_diff_eq_psi_diff ha haz hK, Finset.sum_mul]
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro k hk
  rw [mul_comm, ← div_eq_mul_inv]
  exact b_diff_le_log_div (by linarith) haz hl (Finset.mem_Icc.mp hk).1

theorem no_power_of_same_floor {a z : ℝ} {k q : ℕ} (_hk : 0 < k)
    (hlo : (q : ℝ)^k ≤ a) (hhi : z < ((q+1 : ℕ) : ℝ)^k) :
    ∀ p : ℕ, a < (p : ℝ)^k → z < (p : ℝ)^k := by
  intro p hp
  have hqp : q < p := by
    by_contra! hle
    exact (not_lt_of_ge (show (p : ℝ)^k ≤ a from
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hle) k).trans hlo)) hp
  exact hhi.trans_le (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hqp) k)

theorem psi_row_signed {c C x : ℝ}
    (h : c ≤ (x - Chebyshev.psi x) / √x ∧ (x - Chebyshev.psi x) / √x ≤ C)
    (hx : 0 < x) :
    c * √x ≤ x - Chebyshev.psi x ∧ x - Chebyshev.psi x ≤ C * √x :=
  ⟨(le_div_iff₀ (Real.sqrt_pos.2 hx)).mp h.1, (div_le_iff₀ (Real.sqrt_pos.2 hx)).mp h.2⟩


def table1 : List (ℝ × ℝ × ℝ) := [
  (10000000000, -0.77, 0.85),
  (20000000000, -0.75, 0.64),
  (40000000000, -0.73, 0.80),
  (80000000000, -0.80, 0.86),
  (160000000000, -0.88, 0.68),
  (320000000000, -0.88, 0.78),
  (640000000000, -0.66, 0.74),
  (1000000000000, -0.80, 0.81),
  (2000000000000, -0.79, 0.76),
  (4000000000000, -0.73, 0.73),
  (8000000000000, -0.80, 0.76),
  (16000000000000, -0.80, 0.68),
  (32000000000000, -0.67, 0.93),
  (64000000000000, -0.78, 0.77),
  (100000000000000, -0.79, 0.72),
  (200000000000000, -0.60, 0.76),
  (400000000000000, -0.65, 0.73),
  (800000000000000, -0.81, 0.88),
  (1600000000000000, -0.66, 0.86),
  (3200000000000000, -0.74, 0.86),
  (6400000000000000, -0.73, 0.66),
  (10000000000000000, -0.88, 0.74),
  (20000000000000000, -0.87, 0.70),
  (40000000000000000, -0.65, 0.73),
  (80000000000000000, -0.82, 0.77),
  (160000000000000000, -0.71, 0.92),
  (320000000000000000, -0.78, 0.71),
  (640000000000000000, -0.94, 0.82),
  (1280000000000000000, -0.94, 0.75),
  (2560000000000000000, -0.82, 0.86),
  (5120000000000000000, -0.83, 0.94)
]
/-- Unfolded common Buthe.v1.table_1_interval_bounds. -/
def Table1 : Prop :=
  ∀ p ∈ table1, ∀ (t : ℝ), p.1 ≤ t → t ≤ 2 * p.1 →
    p.2.1 ≤ (t - Chebyshev.psi t) / √t ∧ (t - Chebyshev.psi t) / √t ≤ p.2.2

theorem row20 {x : ℝ} (H : Table1) (h₁ : 20000000000 ≤ x) (h₂ : x ≤ 40000000000) :
    (-0.75) * √x ≤ x - Chebyshev.psi x ∧ x - Chebyshev.psi x ≤ 0.64 * √x := by
  have h := H (20000000000, -0.75, 0.64) (by simp [table1]) x h₁ (by norm_num; exact h₂)
  exact psi_row_signed h (by linarith)

theorem not_prime_of_proper_dvd {p d : ℕ} (h₂ : 2 ≤ d) (hdp : d < p) (hd : d ∣ p) :
    ¬ Nat.Prime p := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with r | r <;> omega

theorem no_prime_square_local :
    ∀ p : ℕ, Nat.Prime p → (20000000000 : ℝ) < (p : ℝ)^2 →
      (20004990720 : ℝ) < (p : ℝ)^2 := by
  intro p hp hl
  by_contra! hu
  have h₁ : 141422 ≤ p := by
    by_contra! hh
    have h' : (p : ℝ)^2 ≤ (141421 : ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show p ≤ 141421 by omega)) _
    norm_num at h'
    linarith
  have h₂ : p ≤ 141438 := by
    by_contra! hh
    have h' : (141439 : ℝ)^2 ≤ (p : ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 141439 ≤ p by omega)) _
    norm_num at h'
    linarith
  interval_cases p
  · exact not_prime_of_proper_dvd (d := 2) (by decide) (by decide) (by decide) hp
  · exact not_prime_of_proper_dvd (d := 3) (by decide) (by decide) (by decide) hp
  · exact not_prime_of_proper_dvd (d := 2) (by decide) (by decide) (by decide) hp
  · exact not_prime_of_proper_dvd (d := 5) (by decide) (by decide) (by decide) hp
  · exact not_prime_of_proper_dvd (d := 2) (by decide) (by decide) (by decide) hp
  · exact not_prime_of_proper_dvd (d := 11) (by decide) (by decide) (by decide) hp
  · exact not_prime_of_proper_dvd (d := 2) (by decide) (by decide) (by decide) hp
  · exact not_prime_of_proper_dvd (d := 3) (by decide) (by decide) (by decide) hp
  · exact not_prime_of_proper_dvd (d := 2) (by decide) (by decide) (by decide) hp
  · exact not_prime_of_proper_dvd (d := 233) (by decide) (by decide) (by decide) hp
  · exact not_prime_of_proper_dvd (d := 2) (by decide) (by decide) (by decide) hp
  · exact not_prime_of_proper_dvd (d := 29) (by decide) (by decide) (by decide) hp
  · exact not_prime_of_proper_dvd (d := 2) (by decide) (by decide) (by decide) hp
  · exact not_prime_of_proper_dvd (d := 3) (by decide) (by decide) (by decide) hp
  · exact not_prime_of_proper_dvd (d := 2) (by decide) (by decide) (by decide) hp
  · exact not_prime_of_proper_dvd (d := 67) (by decide) (by decide) (by decide) hp
  · exact not_prime_of_proper_dvd (d := 2) (by decide) (by decide) (by decide) hp

theorem no_prime_power_local {k : ℕ} (hk : k ∈ Icc 2 34) :
    ∀ p : ℕ, Nat.Prime p → (20000000000 : ℝ) < (p : ℝ)^k →
      (20004990720 : ℝ) < (p : ℝ)^k := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hk
  interval_cases k
  · exact no_prime_square_local
  · intro p _ hp; exact no_power_of_same_floor (q := 2714) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 376) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 114) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 52) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 29) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 19) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 13) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 10) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 8) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 7) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 6) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 5) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 4) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 4) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 4) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 3) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 3) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 3) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 3) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 2) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 2) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 2) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 2) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 2) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 2) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 2) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 2) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 2) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 2) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 2) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 2) (by decide) (by norm_num) (by norm_num) p hp
  · intro p _ hp; exact no_power_of_same_floor (q := 2) (by decide) (by norm_num) (by norm_num) p hp

set_option maxHeartbeats 1500000 in
theorem harmonic35 : (∑ k ∈ Icc (2 : ℕ) 35, (k : ℝ)⁻¹) < 7/2 := by
  have e1 : (∑ k ∈ Icc (2 : ℕ) 1, (k : ℝ)⁻¹) = 0 / 1 := by
    norm_num
  have e2 : (∑ k ∈ Icc (2 : ℕ) 2, (k : ℝ)⁻¹) = 1 / 2 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 1) (by decide), e1]
    norm_num
  have e3 : (∑ k ∈ Icc (2 : ℕ) 3, (k : ℝ)⁻¹) = 5 / 6 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 2) (by decide), e2]
    norm_num
  have e4 : (∑ k ∈ Icc (2 : ℕ) 4, (k : ℝ)⁻¹) = 13 / 12 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 3) (by decide), e3]
    norm_num
  have e5 : (∑ k ∈ Icc (2 : ℕ) 5, (k : ℝ)⁻¹) = 77 / 60 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 4) (by decide), e4]
    norm_num
  have e6 : (∑ k ∈ Icc (2 : ℕ) 6, (k : ℝ)⁻¹) = 29 / 20 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 5) (by decide), e5]
    norm_num
  have e7 : (∑ k ∈ Icc (2 : ℕ) 7, (k : ℝ)⁻¹) = 223 / 140 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 6) (by decide), e6]
    norm_num
  have e8 : (∑ k ∈ Icc (2 : ℕ) 8, (k : ℝ)⁻¹) = 481 / 280 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 7) (by decide), e7]
    norm_num
  have e9 : (∑ k ∈ Icc (2 : ℕ) 9, (k : ℝ)⁻¹) = 4609 / 2520 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 8) (by decide), e8]
    norm_num
  have e10 : (∑ k ∈ Icc (2 : ℕ) 10, (k : ℝ)⁻¹) = 4861 / 2520 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 9) (by decide), e9]
    norm_num
  have e11 : (∑ k ∈ Icc (2 : ℕ) 11, (k : ℝ)⁻¹) = 55991 / 27720 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 10) (by decide), e10]
    norm_num
  have e12 : (∑ k ∈ Icc (2 : ℕ) 12, (k : ℝ)⁻¹) = 58301 / 27720 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 11) (by decide), e11]
    norm_num
  have e13 : (∑ k ∈ Icc (2 : ℕ) 13, (k : ℝ)⁻¹) = 785633 / 360360 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 12) (by decide), e12]
    norm_num
  have e14 : (∑ k ∈ Icc (2 : ℕ) 14, (k : ℝ)⁻¹) = 811373 / 360360 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 13) (by decide), e13]
    norm_num
  have e15 : (∑ k ∈ Icc (2 : ℕ) 15, (k : ℝ)⁻¹) = 835397 / 360360 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 14) (by decide), e14]
    norm_num
  have e16 : (∑ k ∈ Icc (2 : ℕ) 16, (k : ℝ)⁻¹) = 1715839 / 720720 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 15) (by decide), e15]
    norm_num
  have e17 : (∑ k ∈ Icc (2 : ℕ) 17, (k : ℝ)⁻¹) = 29889983 / 12252240 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 16) (by decide), e16]
    norm_num
  have e18 : (∑ k ∈ Icc (2 : ℕ) 18, (k : ℝ)⁻¹) = 10190221 / 4084080 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 17) (by decide), e17]
    norm_num
  have e19 : (∑ k ∈ Icc (2 : ℕ) 19, (k : ℝ)⁻¹) = 197698279 / 77597520 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 18) (by decide), e18]
    norm_num
  have e20 : (∑ k ∈ Icc (2 : ℕ) 20, (k : ℝ)⁻¹) = 40315631 / 15519504 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 19) (by decide), e19]
    norm_num
  have e21 : (∑ k ∈ Icc (2 : ℕ) 21, (k : ℝ)⁻¹) = 13684885 / 5173168 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 20) (by decide), e20]
    norm_num
  have e22 : (∑ k ∈ Icc (2 : ℕ) 22, (k : ℝ)⁻¹) = 13920029 / 5173168 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 21) (by decide), e21]
    norm_num
  have e23 : (∑ k ∈ Icc (2 : ℕ) 23, (k : ℝ)⁻¹) = 325333835 / 118982864 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 22) (by decide), e22]
    norm_num
  have e24 : (∑ k ∈ Icc (2 : ℕ) 24, (k : ℝ)⁻¹) = 990874363 / 356948592 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 23) (by decide), e23]
    norm_num
  have e25 : (∑ k ∈ Icc (2 : ℕ) 25, (k : ℝ)⁻¹) = 25128807667 / 8923714800 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 24) (by decide), e24]
    norm_num
  have e26 : (∑ k ∈ Icc (2 : ℕ) 26, (k : ℝ)⁻¹) = 25472027467 / 8923714800 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 25) (by decide), e25]
    norm_num
  have e27 : (∑ k ∈ Icc (2 : ℕ) 27, (k : ℝ)⁻¹) = 232222818803 / 80313433200 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 26) (by decide), e26]
    norm_num
  have e28 : (∑ k ∈ Icc (2 : ℕ) 28, (k : ℝ)⁻¹) = 235091155703 / 80313433200 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 27) (by decide), e27]
    norm_num
  have e29 : (∑ k ∈ Icc (2 : ℕ) 29, (k : ℝ)⁻¹) = 6897956948587 / 2329089562800 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 28) (by decide), e28]
    norm_num
  have e30 : (∑ k ∈ Icc (2 : ℕ) 30, (k : ℝ)⁻¹) = 6975593267347 / 2329089562800 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 29) (by decide), e29]
    norm_num
  have e31 : (∑ k ∈ Icc (2 : ℕ) 31, (k : ℝ)⁻¹) = 218572480850557 / 72201776446800 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 30) (by decide), e30]
    norm_num
  have e32 : (∑ k ∈ Icc (2 : ℕ) 32, (k : ℝ)⁻¹) = 441657572729039 / 144403552893600 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 31) (by decide), e31]
    norm_num
  have e33 : (∑ k ∈ Icc (2 : ℕ) 33, (k : ℝ)⁻¹) = 40548494360749 / 13127595717600 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 32) (by decide), e32]
    norm_num
  have e34 : (∑ k ∈ Icc (2 : ℕ) 34, (k : ℝ)⁻¹) = 40934600117149 / 13127595717600 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 33) (by decide), e33]
    norm_num
  have e35 : (∑ k ∈ Icc (2 : ℕ) 35, (k : ℝ)⁻¹) = 41309674280509 / 13127595717600 := by
    rw [Finset.sum_Icc_succ_top (a := 2) (b := 34) (by decide), e34]
    norm_num
  rw [e35]; norm_num

theorem local_psi_eq {a z : ℝ} (ha : 20000000000 ≤ a) (haz : a ≤ z)
    (hz : z ≤ 20004990720) :
    Chebyshev.theta z - Chebyshev.theta a = Chebyshev.psi z - Chebyshev.psi a := by
  rw [theta_diff_eq_psi_diff (K := 34) (by linarith) haz (by norm_num; linarith)]
  rw [Finset.sum_eq_zero, sub_zero]
  intro k hk
  apply b_diff_eq_zero_of_no_prime_powers (by linarith) haz (by have := (Finset.mem_Icc.mp hk).1; omega)
  intro p hp hap
  exact hz.trans_lt (no_prime_power_local hk p hp (ha.trans_lt hap))

theorem table20_diff {a z : ℝ} (H : Table1) (ha : 20000000000 ≤ a)
    (haz : a ≤ z) (hz : z ≤ 40000000000) :
    z - a - 0.75 * √a - 0.64 * √z ≤ Chebyshev.psi z - Chebyshev.psi a := by
  linarith [(row20 H ha (haz.trans hz)).1, (row20 H (ha.trans haz) hz).2]

theorem local_count_open {a z : ℝ} (H : Table1) (ha : 20000000000 ≤ a)
    (haz : a ≤ z) (hz : z ≤ 20004990720) :
    (z - a - 0.75 * √a - 0.64 * √z) / log z - 1 ≤ (openPrimes a z).card := by
  have hz1 : 1 < z := by linarith
  have h := theta_diff_le_open_card (show 0 ≤ a by linarith) haz hz1
  rw [local_psi_eq ha haz hz] at h
  have h' := (table20_diff H ha haz (by linarith)).trans h
  have h'' := (div_le_iff₀ (Real.log_pos hz1)).mpr h'
  linarith

theorem exp_nat_lower (n : ℕ) : (27/10 : ℝ)^n ≤ Real.exp (n : ℝ) := by
  have he : (27/10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  simpa only [mul_one] using (show (27/10 : ℝ)^n ≤ Real.exp ((n : ℝ) * 1) by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he n)

theorem sqrt_shift {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    √(a + c * √a) ≤ √a + c/2 := by
  have h : a + c*√a ≤ (√a + c/2)^2 := by nlinarith [Real.sq_sqrt ha, sq_nonneg c]
  simpa only [Real.sqrt_sq (by positivity : 0 ≤ √a + c/2)] using Real.sqrt_le_sqrt h

theorem mem_open_iff {a z : ℝ} (hz : 0 ≤ z) {p : ℕ} :
    p ∈ openPrimes a z ↔ Nat.Prime p ∧ a < (p : ℝ) ∧ (p : ℝ) < z := by
  simp only [openPrimes, Finset.mem_filter, Nat.mem_primesLE, Nat.le_floor_iff hz]
  grind

theorem prime_of_pos_open {a z : ℝ} (hz : 0 ≤ z) (hc : 0 < (openPrimes a z).card) :
    ∃ p : ℕ, Nat.Prime p ∧ a < (p : ℝ) ∧ (p : ℝ) < z := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hc
  exact ⟨p, (mem_open_iff hz).mp hp⟩

theorem prime_1390173 (H : Table1) {a : ℝ} (ha : 20000000000 ≤ a)
    (ha' : a ≤ 20004794000) :
    ∃ p : ℕ, Nat.Prime p ∧ a < (p : ℝ) ∧ (p : ℝ) < a + 1.390173 * √a := by
  let z := a + 1.390173 * √a
  have haz : a ≤ z := by dsimp [z]; linarith [Real.sqrt_nonneg a]
  have hs₁ : (141421 : ℝ) ≤ √a := by
    rw [← Real.sqrt_sq (by norm_num : 0 ≤ (141421 : ℝ))]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hs₂ : √a ≤ (141439 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : 0 ≤ (141439 : ℝ))]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hz : z ≤ 20004990720 := by dsimp [z]; linarith
  have hlog : Real.log z < 24 := by
    apply (Real.log_lt_iff_lt_exp (by linarith : 0 < z)).mpr
    exact (show z < (27/10 : ℝ)^24 by norm_num; linarith).trans_le (exp_nat_lower 24)
  have hsz : √z ≤ √a + 1.390173 / 2 := sqrt_shift (by linarith) (by norm_num)
  have ht : log z < Chebyshev.theta z - Chebyshev.theta a := by
    rw [local_psi_eq ha haz hz]
    have h := table20_diff H ha haz (by linarith)
    change a + 1.390173 * √a - a - 0.75 * √a - 0.64 * √z ≤ _ at h
    linarith only [h, hlog, hs₁, hsz]
  apply prime_of_pos_open (by linarith : 0 ≤ z)
  by_contra! hn
  have hc : (openPrimes a z).card = 0 := by omega
  have h := theta_diff_le_open_card (by linarith) haz (by linarith)
  rw [hc] at h
  norm_num at h
  linarith only [h, ht]

theorem prime_1391 (H : Table1) {a : ℝ} (ha : 20000000000 ≤ a)
    (ha' : a ≤ 39999721000) :
    ∃ p : ℕ, Nat.Prime p ∧ a < (p : ℝ) ∧ (p : ℝ) < a + 1.391 * √a := by
  let z := a + 1.391 * √a
  have haz : a ≤ z := by dsimp [z]; linarith [Real.sqrt_nonneg a]
  have hs₁ : (141421 : ℝ) ≤ √a := by
    rw [← Real.sqrt_sq (by norm_num : 0 ≤ (141421 : ℝ))]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hs₂ : √a ≤ (200000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : 0 ≤ (200000 : ℝ))]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hz : z ≤ 40000000000 := by dsimp [z]; linarith
  have hlog : Real.log z < 25 := by
    apply (Real.log_lt_iff_lt_exp (by linarith : 0 < z)).mpr
    exact (show z < (27/10 : ℝ)^25 by norm_num; linarith).trans_le (exp_nat_lower 25)
  have hnlog : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
  have hsz : √z ≤ √a + 1.391 / 2 := sqrt_shift (by linarith) (by norm_num)
  have h1 := harmonic_window (K := 35) (by linarith) haz
    (by dsimp [z]; linarith [Real.sqrt_nonneg a]) (by norm_num; linarith)
  have h2 := table20_diff H ha haz hz
  have h3 := mul_le_mul_of_nonneg_right harmonic35.le hnlog
  have ht : log z < Chebyshev.theta z - Chebyshev.theta a := by
    change a + 1.391 * √a - a - 0.75 * √a - 0.64 * √z ≤ _ at h2
    linarith only [h1,h2,h3,hs₁,hsz,hlog]
  apply prime_of_pos_open (by linarith : 0 ≤ z)
  by_contra! hn
  have hc : (openPrimes a z).card = 0 := by omega
  have h := theta_diff_le_open_card (by linarith) haz (by linarith)
  rw [hc] at h
  norm_num at h
  linarith only [h, ht]

theorem fixed_window (H : Table1) :
    ∃ p : ℕ, Nat.Prime p ∧ 20000000000 < p ∧ p < 20000196578 := by
  let a : ℝ := 20000000000
  let z : ℝ := 20000196578
  have haz : a ≤ z := by norm_num [a,z]
  have hpsi := table20_diff H (a := a) (z := z) (by norm_num [a]) haz (by norm_num [z])
  have hloc := local_psi_eq (a := a) (z := z) (by norm_num [a]) haz (by norm_num [z])
  have hsa : √a ≤ 141421.36 := by
    rw [← Real.sqrt_sq (by norm_num : 0 ≤ (141421.36 : ℝ))]
    exact Real.sqrt_le_sqrt (by norm_num [a])
  have hsz : √z ≤ 141422.06 := by
    rw [← Real.sqrt_sq (by norm_num : 0 ≤ (141422.06 : ℝ))]
    exact Real.sqrt_le_sqrt (by norm_num [z])
  have ht : 0 < Chebyshev.theta z - Chebyshev.theta a := by
    rw [hloc]
    have heq : z - a = (196578 : ℝ) := by norm_num [a,z]
    rw [heq] at hpsi
    linarith only [hsa, hsz, hpsi]
  have he := open_eq_closed_if_no_right_prime (a := a) (z := z) (by norm_num [a]) haz
    (by
      intro p hp h
      have he : p = 20000196578 := by exact_mod_cast (show (p : ℝ) = 20000196578 from h)
      rw [he] at hp
      exact not_prime_of_proper_dvd (d := 2) (by decide) (by decide) (by decide) hp)
  have hc : 0 < (openPrimes a z).card := by
    by_contra! hn
    have hcard : (closedPrimes a z).card = 0 := by rw [← he]; omega
    have h := theta_diff_le_card (by norm_num [a] : 0 ≤ a) haz
    rw [hcard] at h
    norm_num at h
    linarith
  obtain ⟨p, hp, hpa, hpz⟩ := prime_of_pos_open (by norm_num [z] : 0 ≤ z) hc
  exact ⟨p, hp, by exact_mod_cast (show (20000000000 : ℝ) < p from hpa),
    by exact_mod_cast (show (p : ℝ) < 20000196578 from hpz)⟩

theorem pow_root_reindex {x : ℝ} (hx : 0 ≤ x) {k d : ℕ} (hk : 0 < k) (hd : 0 < d) :
    (root x (k*d))^d = root x k := by
  rw [root, root, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  congr 1
  push_cast
  field_simp

theorem sqrt_root {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 0 < k) :
    √(root x k) = root x (k*2) := by
  rw [← pow_root_reindex hx hk (show 0 < (2 : ℕ) by decide), Real.sqrt_sq (root_nonneg hx _)]

theorem root_ratio_le {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) {k : ℕ} (hk : 2 ≤ k)
    (h : q^(2*k) ≤ x) :
    root x k ≤ (q^(k-2))⁻¹ * √x := by
  let y := root x (2*k)
  have hy : 0 ≤ y := root_nonneg hx _
  have hyq : q ≤ y := (le_root_iff hx hq.le (by omega)).mpr h
  have hpow := pow_le_pow_left₀ hq.le hyq (k-2)
  have hx1 : y^2 = root x k := by
    dsimp [y]
    rw [Nat.mul_comm 2 k]
    exact pow_root_reindex hx (by omega) (by decide)
  have hx2 : y^k = √x := (pow_root_reindex hx (by decide : 0 < (2 : ℕ)) (by omega)).trans (root_two x)
  have hp : q^(k-2) * root x k ≤ √x := calc
    _ ≤ y^(k-2) * y^2 := by rw [← hx1]; gcongr
    _ = _ := by rw [← pow_add, show k-2+2=k by omega, hx2]
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ (pow_pos hq _)).mpr (by simpa [mul_comm] using hp)

theorem root_ratio_ge {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) {k : ℕ} (hk : 2 ≤ k)
    (h : x ≤ q^(2*k)) :
    (q^(k-2))⁻¹ * √x ≤ root x k := by
  let y := root x (2*k)
  have hy : 0 ≤ y := root_nonneg hx _
  have hyq : y ≤ q := (root_le_iff hx hq.le (by omega)).mpr h
  have hpow := pow_le_pow_left₀ hy hyq (k-2)
  have hx1 : y^2 = root x k := by
    dsimp [y]
    rw [Nat.mul_comm 2 k]
    exact pow_root_reindex hx (by omega) (by decide)
  have hx2 : y^k = √x := (pow_root_reindex hx (by decide : 0 < (2 : ℕ)) (by omega)).trans (root_two x)
  have hp : √x ≤ q^(k-2) * root x k := calc
    _ = y^(k-2) * y^2 := by rw [← pow_add, show k-2+2=k by omega, hx2]
    _ ≤ _ := by rw [← hx1]; gcongr
  rw [inv_mul_eq_div]
  exact (div_le_iff₀ (pow_pos hq _)).mpr (by simpa [mul_comm] using hp)

theorem buthe_root {x : ℝ} (H : ButhePsi) (hx : 10^10 ≤ x) (hx' : x ≤ 10^38)
    {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 7) :
    root x k - 0.94 * root x (k*2) ≤ Chebyshev.psi (root x k) ∧
    Chebyshev.psi (root x k) ≤ root x k + 0.94 * root x (k*2) := by
  have hx0 : 0 ≤ x := by norm_num at hx; linarith
  have hx1 : 1 ≤ x := by norm_num at hx; linarith
  have h11 : (11 : ℝ) < root x 7 :=
    (lt_root_iff hx0 (by norm_num) (by decide)).mpr (by norm_num at hx ⊢; linarith)
  have h2 : root x 2 ≤ (10 : ℝ)^19 :=
    (root_le_iff hx0 (by positivity) (by decide)).mpr (by norm_num at hx' ⊢; exact hx')
  have h := abs_le.mp (H (root x k) (h11.trans_le (root_antitone hx1 (by omega) hk'))
    ((root_antitone hx1 (by decide) hk).trans h2))
  rw [sqrt_root hx0 (by omega)] at h
  constructor <;> linarith

noncomputable def rhoUpper (x : ℝ) :=
  √x + root x 3 + root x 5 + 0.94 * (root x 4 + root x 6 + root x 10) - (b x 6 - b x 7)

noncomputable def rhoLower (x : ℝ) :=
  √x + root x 3 + root x 7 - 0.94 * (root x 4 + root x 6 + root x 14) + (b x 5 - b x 6)

/-- Root-wise signed portfolio valid on the whole root-data domain. -/
theorem rho_bounds {x : ℝ} (H : ButhePsi) (hx : 10^10 ≤ x) (hx' : x ≤ 10^38) :
    rhoLower x ≤ Chebyshev.psi x - Chebyshev.theta x ∧
    Chebyshev.psi x - Chebyshev.theta x ≤ rhoUpper x := by
  have hx1 : 1 ≤ x := by norm_num at hx; linarith
  have h2 := buthe_root H hx hx' (k := 2) (by decide) (by decide)
  have h3 := buthe_root H hx hx' (k := 3) (by decide) (by decide)
  have h5 := buthe_root H hx hx' (k := 5) (by decide) (by decide)
  have h7 := buthe_root H hx hx' (k := 7) (by decide) (by decide)
  norm_num only [Nat.reduceMul, root_two] at h2 h3 h5 h7
  obtain ⟨hl, hu⟩ := corrected_CP hx1
  rw [root_two] at hl hu
  unfold rhoLower rhoUpper
  constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.2,h7.1,hl,hu]

/-- Convenience version with no auxiliary theta evaluations and no seventh root. -/
theorem rho_loose {x : ℝ} (H : ButhePsi) (hx : 10^10 ≤ x) (hx' : x ≤ 10^38) :
    √x + root x 3 - 0.94 * (root x 4 + root x 6) ≤ Chebyshev.psi x - Chebyshev.theta x ∧
    Chebyshev.psi x - Chebyshev.theta x ≤
      √x + root x 3 + root x 5 + 0.94 * (root x 4 + root x 6 + root x 10) := by
  have hx1 : 1 ≤ x := by norm_num at hx; linarith
  have h2 := buthe_root H hx hx' (k := 2) (by decide) (by decide)
  have h3 := buthe_root H hx hx' (k := 3) (by decide) (by decide)
  have h5 := buthe_root H hx hx' (k := 5) (by decide) (by decide)
  norm_num only [Nat.reduceMul, root_two] at h2 h3 h5
  obtain ⟨hl, hu⟩ := corrected_CP hx1
  rw [root_two] at hl hu
  have hl' := b_antitone hx1 (m := 5) (n := 6) (by decide) (by decide)
  have hu' := b_antitone hx1 (m := 6) (n := 7) (by decide) (by decide)
  constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.2,hl,hu,hl',hu',
    Chebyshev.psi_nonneg (root x 7)]

theorem rho_gt_sqrt {x : ℝ} (H : ButhePsi) (hx : 10^10 ≤ x) (hx' : x ≤ 10^38) :
    √x < Chebyshev.psi x - Chebyshev.theta x := by
  have hx0 : 0 ≤ x := by norm_num at hx; linarith
  let y := root x 12
  have h₂ : y^2 = root x 6 := pow_root_reindex hx0 (k:=6) (d:=2) (by decide) (by decide)
  have h₃ : y^3 = root x 4 := pow_root_reindex hx0 (k:=4) (d:=3) (by decide) (by decide)
  have h₄ : y^4 = root x 3 := pow_root_reindex hx0 (k:=3) (d:=4) (by decide) (by decide)
  have hy : 2 ≤ y := (le_root_iff hx0 (by norm_num) (by decide)).mpr (by norm_num at hx ⊢; linarith)
  have hp : 0 < y^4 - 0.94*(y^3+y^2) := by
    have hb : 0 < y^2 - 0.94 * (y+1) := by nlinarith [sq_nonneg (y-2)]
    have hmul := mul_pos (show 0 < y^2 by positivity) hb
    nlinarith only [hmul]
  have hh := (rho_loose H hx hx').1
  rw [← h₂, ← h₃, ← h₄] at hh
  linarith only [hp, hh]

theorem signed_theta_from_signed_psi {x l u : ℝ} (H : ButhePsi) (hx : 10^10 ≤ x)
    (hx' : x ≤ 10^38) (hl : l ≤ x - Chebyshev.psi x) (hu : x - Chebyshev.psi x ≤ u) :
    l + rhoLower x ≤ x - Chebyshev.theta x ∧ x - Chebyshev.theta x ≤ u + rhoUpper x := by
  obtain ⟨hb, hc⟩ := rho_bounds H hx hx'
  constructor <;> linarith only [hl, hu, hb, hc]

def thetaCaps : List ((ℝ × ℝ × ℝ) × ℝ × ℝ) := [
  ((10000000000, -0.77, 0.85), 0.245784, 1.876048),
  ((20000000000, -0.75, 0.64), 0.264253, 1.662924),
  ((40000000000, -0.73, 0.80), 0.282857, 1.820191),
  ((80000000000, -0.80, 0.86), 0.211586, 1.877797),
  ((160000000000, -0.88, 0.68), 0.130431, 1.695698),
  ((320000000000, -0.88, 0.78), 0.129384, 1.793856),
  ((640000000000, -0.66, 0.74), 0.348436, 1.752238),
  ((1000000000000, -0.80, 0.81), 0.207874, 1.821301),
  ((2000000000000, -0.79, 0.76), 0.217071, 1.769990),
  ((4000000000000, -0.73, 0.73), 0.276347, 1.738836),
  ((8000000000000, -0.80, 0.76), 0.205693, 1.767819),
  ((16000000000000, -0.80, 0.68), 0.205105, 1.686922),
  ((32000000000000, -0.67, 0.93), 0.334575, 1.936130),
  ((64000000000000, -0.78, 0.77), 0.224098, 1.775431),
  ((100000000000000, -0.79, 0.72), 0.213817, 1.725025),
  ((200000000000000, -0.60, 0.76), 0.403417, 1.764455),
  ((400000000000000, -0.65, 0.73), 0.353059, 1.733950),
  ((800000000000000, -0.81, 0.88), 0.192737, 1.883504),
  ((1600000000000000, -0.66, 0.86), 0.342448, 1.863109),
  ((3200000000000000, -0.74, 0.86), 0.262189, 1.862760),
  ((6400000000000000, -0.73, 0.66), 0.271957, 1.662450),
  ((10000000000000000, -0.88, 0.74), 0.121821, 1.742270),
  ((20000000000000000, -0.87, 0.70), 0.131627, 1.702016),
  ((40000000000000000, -0.65, 0.73), 0.351454, 1.731790),
  ((80000000000000000, -0.82, 0.77), 0.181299, 1.771591),
  ((160000000000000000, -0.71, 0.92), 0.291160, 1.921413),
  ((320000000000000000, -0.78, 0.71), 0.221036, 1.711256),
  ((640000000000000000, -0.94, 0.82), 0.060925, 1.821117),
  ((1280000000000000000, -0.94, 0.75), 0.060826, 1.750993),
  ((2560000000000000000, -0.82, 0.86), 0.180737, 1.860883),
  ((5120000000000000000, -0.83, 0.94), 0.170658, 1.940785)
]

theorem row_cap_core (P : ButhePsi) (T : Table1) {x A m M : ℝ}
    (hp : (A,m,M) ∈ table1) (ha : A ≤ x) (hb : x ≤ 2*A)
    (hx : 10^10 ≤ x) (hx' : x ≤ 10^19) :
    (m+1)*√x + root x 3 - 0.94*(root x 4 + root x 6) ≤ x - Chebyshev.theta x ∧
    x - Chebyshev.theta x ≤ (M+1)*√x + root x 3 + root x 5 +
      0.94*(root x 4 + root x 6 + root x 10) := by
  have hs := psi_row_signed (T (A,m,M) hp x ha hb) (by norm_num at hx; linarith)
  have hs' := rho_loose P hx (by norm_num at hx' ⊢; linarith)
  dsimp at hs
  constructor <;> linarith only [hs.1, hs.2, hs'.1, hs'.2]

set_option maxHeartbeats 10000000 in
theorem theta_table_caps (P : ButhePsi) (T : Table1) {p : (ℝ × ℝ × ℝ) × ℝ × ℝ}
    (hp : p ∈ thetaCaps) {x : ℝ} (ha : p.1.1 ≤ x) (hb : x ≤ 2*p.1.1)
    (hx : 10^10 ≤ x) (hx' : x ≤ 10^19) :
    p.2.1*√x ≤ x - Chebyshev.theta x ∧ x - Chebyshev.theta x ≤ p.2.2*√x := by
  have hx0 : 0 ≤ x := by norm_num at hx; linarith
  have hs := Real.sqrt_nonneg x
  simp only [thetaCaps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := row_cap_core P T (A := 10000000000) (m := -0.77) (M := 0.85) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 232079/5000) (by norm_num) (k := 3) (by decide)
      ((show (232079/5000 : ℝ)^(2*3) ≤ 10000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 177827/10000) (by norm_num) (k := 4) (by decide)
      ((show (177827/10000 : ℝ)^(2*4) ≤ 10000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 10/1) (by norm_num) (k := 5) (by decide)
      ((show (10/1 : ℝ)^(2*5) ≤ 10000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 68129/10000) (by norm_num) (k := 6) (by decide)
      ((show (68129/10000 : ℝ)^(2*6) ≤ 10000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 15811/5000) (by norm_num) (k := 10) (by decide)
      ((show (15811/5000 : ℝ)^(2*10) ≤ 10000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 521001/10000) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*10000000000 : ℝ) ≤ (521001/10000 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 20000000000) (m := -0.75) (M := 0.64) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 521/10) (by norm_num) (k := 3) (by decide)
      ((show (521/10 : ℝ)^(2*3) ≤ 20000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 96961/5000) (by norm_num) (k := 4) (by decide)
      ((show (96961/5000 : ℝ)^(2*4) ≤ 20000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 107177/10000) (by norm_num) (k := 5) (by decide)
      ((show (107177/10000 : ℝ)^(2*5) ≤ 20000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 3609/500) (by norm_num) (k := 6) (by decide)
      ((show (3609/500 : ℝ)^(2*6) ≤ 20000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 32737/10000) (by norm_num) (k := 10) (by decide)
      ((show (32737/10000 : ℝ)^(2*10) ≤ 20000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 146201/2500) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*20000000000 : ℝ) ≤ (146201/2500 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 40000000000) (m := -0.73) (M := 0.80) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 584803/10000) (by norm_num) (k := 3) (by decide)
      ((show (584803/10000 : ℝ)^(2*3) ≤ 40000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 105737/5000) (by norm_num) (k := 4) (by decide)
      ((show (105737/5000 : ℝ)^(2*4) ≤ 40000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 114869/10000) (by norm_num) (k := 5) (by decide)
      ((show (114869/10000 : ℝ)^(2*5) ≤ 40000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 9559/1250) (by norm_num) (k := 6) (by decide)
      ((show (9559/1250 : ℝ)^(2*6) ≤ 40000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 8473/2500) (by norm_num) (k := 10) (by decide)
      ((show (8473/2500 : ℝ)^(2*10) ≤ 40000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 32821/500) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*40000000000 : ℝ) ≤ (32821/500 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 80000000000) (m := -0.80) (M := 0.86) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 656419/10000) (by norm_num) (k := 3) (by decide)
      ((show (656419/10000 : ℝ)^(2*3) ≤ 80000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 115307/5000) (by norm_num) (k := 4) (by decide)
      ((show (115307/5000 : ℝ)^(2*4) ≤ 80000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 61557/5000) (by norm_num) (k := 5) (by decide)
      ((show (61557/5000 : ℝ)^(2*5) ≤ 80000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 81019/10000) (by norm_num) (k := 6) (by decide)
      ((show (81019/10000 : ℝ)^(2*6) ≤ 80000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 35087/10000) (by norm_num) (k := 10) (by decide)
      ((show (35087/10000 : ℝ)^(2*10) ≤ 80000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 736807/10000) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*80000000000 : ℝ) ≤ (736807/10000 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 160000000000) (m := -0.88) (M := 0.68) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 368403/5000) (by norm_num) (k := 3) (by decide)
      ((show (368403/5000 : ℝ)^(2*3) ≤ 160000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 125743/5000) (by norm_num) (k := 4) (by decide)
      ((show (125743/5000 : ℝ)^(2*4) ≤ 160000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 2639/200) (by norm_num) (k := 5) (by decide)
      ((show (2639/200 : ℝ)^(2*5) ≤ 160000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 85837/10000) (by norm_num) (k := 6) (by decide)
      ((show (85837/10000 : ℝ)^(2*6) ≤ 160000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 1453/400) (by norm_num) (k := 10) (by decide)
      ((show (1453/400 : ℝ)^(2*10) ≤ 160000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 413519/5000) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*160000000000 : ℝ) ≤ (413519/5000 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 320000000000) (m := -0.88) (M := 0.78) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 827037/10000) (by norm_num) (k := 3) (by decide)
      ((show (827037/10000 : ℝ)^(2*3) ≤ 320000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 34281/1250) (by norm_num) (k := 4) (by decide)
      ((show (34281/1250 : ℝ)^(2*4) ≤ 320000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 141421/10000) (by norm_num) (k := 5) (by decide)
      ((show (141421/10000 : ℝ)^(2*5) ≤ 320000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 90941/10000) (by norm_num) (k := 6) (by decide)
      ((show (90941/10000 : ℝ)^(2*6) ≤ 320000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 18803/5000) (by norm_num) (k := 10) (by decide)
      ((show (18803/5000 : ℝ)^(2*10) ≤ 320000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 464159/5000) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*320000000000 : ℝ) ≤ (464159/5000 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 640000000000) (m := -0.66) (M := 0.74) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 928317/10000) (by norm_num) (k := 3) (by decide)
      ((show (928317/10000 : ℝ)^(2*3) ≤ 640000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 299069/10000) (by norm_num) (k := 4) (by decide)
      ((show (299069/10000 : ℝ)^(2*4) ≤ 640000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 151571/10000) (by norm_num) (k := 5) (by decide)
      ((show (151571/10000 : ℝ)^(2*5) ≤ 640000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 96349/10000) (by norm_num) (k := 6) (by decide)
      ((show (96349/10000 : ℝ)^(2*6) ≤ 640000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 9733/2500) (by norm_num) (k := 10) (by decide)
      ((show (9733/2500 : ℝ)^(2*10) ≤ 640000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 521001/5000) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*640000000000 : ℝ) ≤ (521001/5000 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 1000000000000) (m := -0.80) (M := 0.81) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 100/1) (by norm_num) (k := 3) (by decide)
      ((show (100/1 : ℝ)^(2*3) ≤ 1000000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 316227/10000) (by norm_num) (k := 4) (by decide)
      ((show (316227/10000 : ℝ)^(2*4) ≤ 1000000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 158489/10000) (by norm_num) (k := 5) (by decide)
      ((show (158489/10000 : ℝ)^(2*5) ≤ 1000000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 10/1) (by norm_num) (k := 6) (by decide)
      ((show (10/1 : ℝ)^(2*6) ≤ 1000000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 3981/1000) (by norm_num) (k := 10) (by decide)
      ((show (3981/1000 : ℝ)^(2*10) ≤ 1000000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 1122463/10000) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*1000000000000 : ℝ) ≤ (1122463/10000 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 2000000000000) (m := -0.79) (M := 0.76) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 561231/5000) (by norm_num) (k := 3) (by decide)
      ((show (561231/5000 : ℝ)^(2*3) ≤ 2000000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 21553/625) (by norm_num) (k := 4) (by decide)
      ((show (21553/625 : ℝ)^(2*4) ≤ 2000000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 21233/1250) (by norm_num) (k := 5) (by decide)
      ((show (21233/1250 : ℝ)^(2*5) ≤ 2000000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 52973/5000) (by norm_num) (k := 6) (by decide)
      ((show (52973/5000 : ℝ)^(2*6) ≤ 2000000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 20607/5000) (by norm_num) (k := 10) (by decide)
      ((show (20607/5000 : ℝ)^(2*10) ≤ 2000000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 629961/5000) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*2000000000000 : ℝ) ≤ (629961/5000 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 4000000000000) (m := -0.73) (M := 0.73) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 1259921/10000) (by norm_num) (k := 3) (by decide)
      ((show (1259921/10000 : ℝ)^(2*3) ≤ 4000000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 18803/500) (by norm_num) (k := 4) (by decide)
      ((show (18803/500 : ℝ)^(2*4) ≤ 4000000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 22757/1250) (by norm_num) (k := 5) (by decide)
      ((show (22757/1250 : ℝ)^(2*5) ≤ 4000000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 56123/5000) (by norm_num) (k := 6) (by decide)
      ((show (56123/5000 : ℝ)^(2*6) ≤ 4000000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 10667/2500) (by norm_num) (k := 10) (by decide)
      ((show (10667/2500 : ℝ)^(2*10) ≤ 4000000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 707107/5000) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*4000000000000 : ℝ) ≤ (707107/5000 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 8000000000000) (m := -0.80) (M := 0.76) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 1414213/10000) (by norm_num) (k := 3) (by decide)
      ((show (1414213/10000 : ℝ)^(2*3) ≤ 8000000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 25631/625) (by norm_num) (k := 4) (by decide)
      ((show (25631/625 : ℝ)^(2*4) ≤ 8000000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 195123/10000) (by norm_num) (k := 5) (by decide)
      ((show (195123/10000 : ℝ)^(2*5) ≤ 8000000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 2973/250) (by norm_num) (k := 6) (by decide)
      ((show (2973/250 : ℝ)^(2*6) ≤ 8000000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 11043/2500) (by norm_num) (k := 10) (by decide)
      ((show (11043/2500 : ℝ)^(2*10) ≤ 8000000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 793701/5000) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*8000000000000 : ℝ) ≤ (793701/5000 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 16000000000000) (m := -0.80) (M := 0.68) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 1587401/10000) (by norm_num) (k := 3) (by decide)
      ((show (1587401/10000 : ℝ)^(2*3) ≤ 16000000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 447213/10000) (by norm_num) (k := 4) (by decide)
      ((show (447213/10000 : ℝ)^(2*4) ≤ 16000000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 209127/10000) (by norm_num) (k := 5) (by decide)
      ((show (209127/10000 : ℝ)^(2*5) ≤ 16000000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 15749/1250) (by norm_num) (k := 6) (by decide)
      ((show (15749/1250 : ℝ)^(2*6) ≤ 16000000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 4573/1000) (by norm_num) (k := 10) (by decide)
      ((show (4573/1000 : ℝ)^(2*10) ≤ 16000000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 890899/5000) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*16000000000000 : ℝ) ≤ (890899/5000 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 32000000000000) (m := -0.67) (M := 0.93) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 1781797/10000) (by norm_num) (k := 3) (by decide)
      ((show (1781797/10000 : ℝ)^(2*3) ≤ 32000000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 487689/10000) (by norm_num) (k := 4) (by decide)
      ((show (487689/10000 : ℝ)^(2*4) ≤ 32000000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 224137/10000) (by norm_num) (k := 5) (by decide)
      ((show (224137/10000 : ℝ)^(2*5) ≤ 32000000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 133483/10000) (by norm_num) (k := 6) (by decide)
      ((show (133483/10000 : ℝ)^(2*6) ≤ 32000000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 47343/10000) (by norm_num) (k := 10) (by decide)
      ((show (47343/10000 : ℝ)^(2*10) ≤ 32000000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 2000001/10000) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*32000000000000 : ℝ) ≤ (2000001/10000 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 64000000000000) (m := -0.78) (M := 0.77) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 200/1) (by norm_num) (k := 3) (by decide)
      ((show (200/1 : ℝ)^(2*3) ≤ 64000000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 531829/10000) (by norm_num) (k := 4) (by decide)
      ((show (531829/10000 : ℝ)^(2*4) ≤ 64000000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 15014/625) (by norm_num) (k := 5) (by decide)
      ((show (15014/625 : ℝ)^(2*5) ≤ 64000000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 141421/10000) (by norm_num) (k := 6) (by decide)
      ((show (141421/10000 : ℝ)^(2*6) ≤ 64000000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 12253/2500) (by norm_num) (k := 10) (by decide)
      ((show (12253/2500 : ℝ)^(2*10) ≤ 64000000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 89797/400) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*64000000000000 : ℝ) ≤ (89797/400 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 100000000000000) (m := -0.79) (M := 0.72) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 1077217/5000) (by norm_num) (k := 3) (by decide)
      ((show (1077217/5000 : ℝ)^(2*3) ≤ 100000000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 562341/10000) (by norm_num) (k := 4) (by decide)
      ((show (562341/10000 : ℝ)^(2*4) ≤ 100000000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 62797/2500) (by norm_num) (k := 5) (by decide)
      ((show (62797/2500 : ℝ)^(2*5) ≤ 100000000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 146779/10000) (by norm_num) (k := 6) (by decide)
      ((show (146779/10000 : ℝ)^(2*6) ≤ 100000000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 25059/5000) (by norm_num) (k := 10) (by decide)
      ((show (25059/5000 : ℝ)^(2*10) ≤ 100000000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 151142/625) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*100000000000000 : ℝ) ≤ (151142/625 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 200000000000000) (m := -0.60) (M := 0.76) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 2418271/10000) (by norm_num) (k := 3) (by decide)
      ((show (2418271/10000 : ℝ)^(2*3) ≤ 200000000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 613237/10000) (by norm_num) (k := 4) (by decide)
      ((show (613237/10000 : ℝ)^(2*4) ≤ 200000000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 269217/10000) (by norm_num) (k := 5) (by decide)
      ((show (269217/10000 : ℝ)^(2*5) ≤ 200000000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 155507/10000) (by norm_num) (k := 6) (by decide)
      ((show (155507/10000 : ℝ)^(2*6) ≤ 200000000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 25943/5000) (by norm_num) (k := 10) (by decide)
      ((show (25943/5000 : ℝ)^(2*10) ≤ 200000000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 1357209/5000) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*200000000000000 : ℝ) ≤ (1357209/5000 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 400000000000000) (m := -0.65) (M := 0.73) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 2714417/10000) (by norm_num) (k := 3) (by decide)
      ((show (2714417/10000 : ℝ)^(2*3) ≤ 400000000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 33437/500) (by norm_num) (k := 4) (by decide)
      ((show (33437/500 : ℝ)^(2*4) ≤ 400000000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 288539/10000) (by norm_num) (k := 5) (by decide)
      ((show (288539/10000 : ℝ)^(2*5) ≤ 400000000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 82377/5000) (by norm_num) (k := 6) (by decide)
      ((show (82377/5000 : ℝ)^(2*6) ≤ 400000000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 10743/2000) (by norm_num) (k := 10) (by decide)
      ((show (10743/2000 : ℝ)^(2*10) ≤ 400000000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 3046831/10000) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*400000000000000 : ℝ) ≤ (3046831/10000 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 800000000000000) (m := -0.81) (M := 0.88) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 304683/1000) (by norm_num) (k := 3) (by decide)
      ((show (304683/1000 : ℝ)^(2*3) ≤ 800000000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 364633/5000) (by norm_num) (k := 4) (by decide)
      ((show (364633/5000 : ℝ)^(2*4) ≤ 800000000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 309249/10000) (by norm_num) (k := 5) (by decide)
      ((show (309249/10000 : ℝ)^(2*5) ≤ 800000000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 174551/10000) (by norm_num) (k := 6) (by decide)
      ((show (174551/10000 : ℝ)^(2*6) ≤ 800000000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 5561/1000) (by norm_num) (k := 10) (by decide)
      ((show (5561/1000 : ℝ)^(2*10) ≤ 800000000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 213747/625) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*800000000000000 : ℝ) ≤ (213747/625 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 1600000000000000) (m := -0.66) (M := 0.86) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 3419951/10000) (by norm_num) (k := 3) (by decide)
      ((show (3419951/10000 : ℝ)^(2*3) ≤ 1600000000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 79527/1000) (by norm_num) (k := 4) (by decide)
      ((show (79527/1000 : ℝ)^(2*4) ≤ 1600000000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 66289/2000) (by norm_num) (k := 5) (by decide)
      ((show (66289/2000 : ℝ)^(2*5) ≤ 1600000000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 184931/10000) (by norm_num) (k := 6) (by decide)
      ((show (184931/10000 : ℝ)^(2*6) ≤ 1600000000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 57571/10000) (by norm_num) (k := 10) (by decide)
      ((show (57571/10000 : ℝ)^(2*10) ≤ 1600000000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 3838767/10000) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*1600000000000000 : ℝ) ≤ (3838767/10000 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 3200000000000000) (m := -0.74) (M := 0.86) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 1919383/5000) (by norm_num) (k := 3) (by decide)
      ((show (1919383/5000 : ℝ)^(2*3) ≤ 3200000000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 54203/625) (by norm_num) (k := 4) (by decide)
      ((show (54203/625 : ℝ)^(2*4) ≤ 3200000000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 177617/5000) (by norm_num) (k := 5) (by decide)
      ((show (177617/5000 : ℝ)^(2*5) ≤ 3200000000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 195927/10000) (by norm_num) (k := 6) (by decide)
      ((show (195927/10000 : ℝ)^(2*6) ≤ 3200000000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 59601/10000) (by norm_num) (k := 10) (by decide)
      ((show (59601/10000 : ℝ)^(2*10) ≤ 3200000000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 430887/1000) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*3200000000000000 : ℝ) ≤ (430887/1000 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 6400000000000000) (m := -0.73) (M := 0.66) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 4308869/10000) (by norm_num) (k := 3) (by decide)
      ((show (4308869/10000 : ℝ)^(2*3) ≤ 6400000000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 945741/10000) (by norm_num) (k := 4) (by decide)
      ((show (945741/10000 : ℝ)^(2*4) ≤ 6400000000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 38073/1000) (by norm_num) (k := 5) (by decide)
      ((show (38073/1000 : ℝ)^(2*5) ≤ 6400000000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 103789/5000) (by norm_num) (k := 6) (by decide)
      ((show (103789/5000 : ℝ)^(2*6) ≤ 6400000000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 61703/10000) (by norm_num) (k := 10) (by decide)
      ((show (61703/10000 : ℝ)^(2*10) ≤ 6400000000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 4836543/10000) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*6400000000000000 : ℝ) ≤ (4836543/10000 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 10000000000000000) (m := -0.88) (M := 0.74) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 1160397/2500) (by norm_num) (k := 3) (by decide)
      ((show (1160397/2500 : ℝ)^(2*3) ≤ 10000000000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 100/1) (by norm_num) (k := 4) (by decide)
      ((show (100/1 : ℝ)^(2*4) ≤ 10000000000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 398107/10000) (by norm_num) (k := 5) (by decide)
      ((show (398107/10000 : ℝ)^(2*5) ≤ 10000000000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 215443/10000) (by norm_num) (k := 6) (by decide)
      ((show (215443/10000 : ℝ)^(2*6) ≤ 10000000000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 12619/2000) (by norm_num) (k := 10) (by decide)
      ((show (12619/2000 : ℝ)^(2*10) ≤ 10000000000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 651251/1250) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*10000000000000000 : ℝ) ≤ (651251/1250 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 20000000000000000) (m := -0.87) (M := 0.70) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 5210007/10000) (by norm_num) (k := 3) (by decide)
      ((show (5210007/10000 : ℝ)^(2*3) ≤ 20000000000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 1090507/10000) (by norm_num) (k := 4) (by decide)
      ((show (1090507/10000 : ℝ)^(2*4) ≤ 20000000000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 10667/250) (by norm_num) (k := 5) (by decide)
      ((show (10667/250 : ℝ)^(2*5) ≤ 20000000000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 114127/5000) (by norm_num) (k := 6) (by decide)
      ((show (114127/5000 : ℝ)^(2*6) ≤ 20000000000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 1633/250) (by norm_num) (k := 10) (by decide)
      ((show (1633/250 : ℝ)^(2*10) ≤ 20000000000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 1462009/2500) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*20000000000000000 : ℝ) ≤ (1462009/2500 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 40000000000000000) (m := -0.65) (M := 0.73) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 1169607/2000) (by norm_num) (k := 3) (by decide)
      ((show (1169607/2000 : ℝ)^(2*3) ≤ 40000000000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 1189207/10000) (by norm_num) (k := 4) (by decide)
      ((show (1189207/10000 : ℝ)^(2*4) ≤ 40000000000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 91461/2000) (by norm_num) (k := 5) (by decide)
      ((show (91461/2000 : ℝ)^(2*5) ≤ 40000000000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 241827/10000) (by norm_num) (k := 6) (by decide)
      ((show (241827/10000 : ℝ)^(2*6) ≤ 40000000000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 8453/1250) (by norm_num) (k := 10) (by decide)
      ((show (8453/1250 : ℝ)^(2*10) ≤ 40000000000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 3282099/5000) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*40000000000000000 : ℝ) ≤ (3282099/5000 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 80000000000000000) (m := -0.82) (M := 0.77) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 6564197/10000) (by norm_num) (k := 3) (by decide)
      ((show (6564197/10000 : ℝ)^(2*3) ≤ 80000000000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 1296839/10000) (by norm_num) (k := 4) (by decide)
      ((show (1296839/10000 : ℝ)^(2*4) ≤ 80000000000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 490127/10000) (by norm_num) (k := 5) (by decide)
      ((show (490127/10000 : ℝ)^(2*5) ≤ 80000000000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 128103/5000) (by norm_num) (k := 6) (by decide)
      ((show (128103/5000 : ℝ)^(2*6) ≤ 80000000000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 70009/10000) (by norm_num) (k := 10) (by decide)
      ((show (70009/10000 : ℝ)^(2*10) ≤ 80000000000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 7368063/10000) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*80000000000000000 : ℝ) ≤ (7368063/10000 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 160000000000000000) (m := -0.71) (M := 0.92) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 3684031/5000) (by norm_num) (k := 3) (by decide)
      ((show (3684031/5000 : ℝ)^(2*3) ≤ 160000000000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 1414213/10000) (by norm_num) (k := 4) (by decide)
      ((show (1414213/10000 : ℝ)^(2*4) ≤ 160000000000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 105061/2000) (by norm_num) (k := 5) (by decide)
      ((show (105061/2000 : ℝ)^(2*5) ≤ 160000000000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 271441/10000) (by norm_num) (k := 6) (by decide)
      ((show (271441/10000 : ℝ)^(2*6) ≤ 160000000000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 72477/10000) (by norm_num) (k := 10) (by decide)
      ((show (72477/10000 : ℝ)^(2*10) ≤ 160000000000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 2067593/2500) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*160000000000000000 : ℝ) ≤ (2067593/2500 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 320000000000000000) (m := -0.78) (M := 0.71) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 8270371/10000) (by norm_num) (k := 3) (by decide)
      ((show (8270371/10000 : ℝ)^(2*3) ≤ 320000000000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 154221/1000) (by norm_num) (k := 4) (by decide)
      ((show (154221/1000 : ℝ)^(2*4) ≤ 320000000000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 35188/625) (by norm_num) (k := 5) (by decide)
      ((show (35188/625 : ℝ)^(2*5) ≤ 320000000000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 143791/5000) (by norm_num) (k := 6) (by decide)
      ((show (143791/5000 : ℝ)^(2*6) ≤ 320000000000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 75033/10000) (by norm_num) (k := 10) (by decide)
      ((show (75033/10000 : ℝ)^(2*10) ≤ 320000000000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 4641589/5000) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*320000000000000000 : ℝ) ≤ (4641589/5000 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 640000000000000000) (m := -0.94) (M := 0.82) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 9283177/10000) (by norm_num) (k := 3) (by decide)
      ((show (9283177/10000 : ℝ)^(2*3) ≤ 640000000000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 105112/625) (by norm_num) (k := 4) (by decide)
      ((show (105112/625 : ℝ)^(2*4) ≤ 640000000000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 603417/10000) (by norm_num) (k := 5) (by decide)
      ((show (603417/10000 : ℝ)^(2*5) ≤ 640000000000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 304683/10000) (by norm_num) (k := 6) (by decide)
      ((show (304683/10000 : ℝ)^(2*6) ≤ 640000000000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 77679/10000) (by norm_num) (k := 10) (by decide)
      ((show (77679/10000 : ℝ)^(2*10) ≤ 640000000000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 2084003/2000) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*640000000000000000 : ℝ) ≤ (2084003/2000 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 1280000000000000000) (m := -0.94) (M := 0.75) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 5210007/5000) (by norm_num) (k := 3) (by decide)
      ((show (5210007/5000 : ℝ)^(2*3) ≤ 1280000000000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 229251/1250) (by norm_num) (k := 4) (by decide)
      ((show (229251/1250 : ℝ)^(2*4) ≤ 1280000000000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 646727/10000) (by norm_num) (k := 5) (by decide)
      ((show (646727/10000 : ℝ)^(2*5) ≤ 1280000000000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 807/25) (by norm_num) (k := 6) (by decide)
      ((show (807/25 : ℝ)^(2*6) ≤ 1280000000000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 80419/10000) (by norm_num) (k := 10) (by decide)
      ((show (80419/10000 : ℝ)^(2*10) ≤ 1280000000000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 11696071/10000) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*1280000000000000000 : ℝ) ≤ (11696071/10000 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 2560000000000000000) (m := -0.82) (M := 0.86) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 1169607/1000) (by norm_num) (k := 3) (by decide)
      ((show (1169607/1000 : ℝ)^(2*3) ≤ 2560000000000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 200/1) (by norm_num) (k := 4) (by decide)
      ((show (200/1 : ℝ)^(2*4) ≤ 2560000000000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 86643/1250) (by norm_num) (k := 5) (by decide)
      ((show (86643/1250 : ℝ)^(2*5) ≤ 2560000000000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 68399/2000) (by norm_num) (k := 6) (by decide)
      ((show (68399/2000 : ℝ)^(2*6) ≤ 2560000000000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 16651/2000) (by norm_num) (k := 10) (by decide)
      ((show (16651/2000 : ℝ)^(2*10) ≤ 2560000000000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 3282099/2500) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*2560000000000000000 : ℝ) ≤ (3282099/2500 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]
  · have h := row_cap_core P T (A := 5120000000000000000) (m := -0.83) (M := 0.94) (by simp [table1]) ha hb hx hx'
    have h3 := root_ratio_le hx0 (q := 2625679/2000) (by norm_num) (k := 3) (by decide)
      ((show (2625679/2000 : ℝ)^(2*3) ≤ 5120000000000000000 by norm_num).trans ha)
    have h4 := root_ratio_le hx0 (q := 436203/2000) (by norm_num) (k := 4) (by decide)
      ((show (436203/2000 : ℝ)^(2*4) ≤ 5120000000000000000 by norm_num).trans ha)
    have h5 := root_ratio_le hx0 (q := 371447/5000) (by norm_num) (k := 5) (by decide)
      ((show (371447/5000 : ℝ)^(2*5) ≤ 5120000000000000000 by norm_num).trans ha)
    have h6 := root_ratio_le hx0 (q := 362331/10000) (by norm_num) (k := 6) (by decide)
      ((show (362331/10000 : ℝ)^(2*6) ≤ 5120000000000000000 by norm_num).trans ha)
    have h10 := root_ratio_le hx0 (q := 86191/10000) (by norm_num) (k := 10) (by decide)
      ((show (86191/10000 : ℝ)^(2*10) ≤ 5120000000000000000 by norm_num).trans ha)
    have h3l := root_ratio_ge hx0 (q := 7368063/5000) (by norm_num) (k := 3) (by decide)
      (hb.trans (show (2*5120000000000000000 : ℝ) ≤ (7368063/5000 : ℝ)^(2*3) by norm_num))
    norm_num at h3 h4 h5 h6 h10 h3l
    constructor <;> dsimp <;> linarith only [h.1,h.2,h3,h4,h5,h6,h10,h3l,hs]

theorem cap_global (P : ButhePsi) (T : Table1) {x : ℝ}
    (hx : 10^10 ≤ x) (hx' : x ≤ 10^19) :
    0.060825*√x ≤ x - Chebyshev.theta x ∧ x - Chebyshev.theta x ≤ 1.940785*√x := by
  have hs := Real.sqrt_nonneg x
  have ⟨p,hp,ha,hb,hlo,hhi⟩ : ∃ p ∈ thetaCaps,
      p.1.1 ≤ x ∧ x ≤ 2*p.1.1 ∧ 0.060825 ≤ p.2.1 ∧ p.2.2 ≤ 1.940785 := by
    rcases le_or_gt x (20000000000 : ℝ) with h0|h0
    · refine ⟨((10000000000,-0.77,0.85),0.245784,1.876048), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (40000000000 : ℝ) with h1|h1
    · refine ⟨((20000000000,-0.75,0.64),0.264253,1.662924), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (80000000000 : ℝ) with h2|h2
    · refine ⟨((40000000000,-0.73,0.80),0.282857,1.820191), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (160000000000 : ℝ) with h3|h3
    · refine ⟨((80000000000,-0.80,0.86),0.211586,1.877797), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (320000000000 : ℝ) with h4|h4
    · refine ⟨((160000000000,-0.88,0.68),0.130431,1.695698), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (640000000000 : ℝ) with h5|h5
    · refine ⟨((320000000000,-0.88,0.78),0.129384,1.793856), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (1000000000000 : ℝ) with h6|h6
    · refine ⟨((640000000000,-0.66,0.74),0.348436,1.752238), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (2000000000000 : ℝ) with h7|h7
    · refine ⟨((1000000000000,-0.80,0.81),0.207874,1.821301), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (4000000000000 : ℝ) with h8|h8
    · refine ⟨((2000000000000,-0.79,0.76),0.217071,1.769990), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (8000000000000 : ℝ) with h9|h9
    · refine ⟨((4000000000000,-0.73,0.73),0.276347,1.738836), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (16000000000000 : ℝ) with h10|h10
    · refine ⟨((8000000000000,-0.80,0.76),0.205693,1.767819), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (32000000000000 : ℝ) with h11|h11
    · refine ⟨((16000000000000,-0.80,0.68),0.205105,1.686922), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (64000000000000 : ℝ) with h12|h12
    · refine ⟨((32000000000000,-0.67,0.93),0.334575,1.936130), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (100000000000000 : ℝ) with h13|h13
    · refine ⟨((64000000000000,-0.78,0.77),0.224098,1.775431), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (200000000000000 : ℝ) with h14|h14
    · refine ⟨((100000000000000,-0.79,0.72),0.213817,1.725025), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (400000000000000 : ℝ) with h15|h15
    · refine ⟨((200000000000000,-0.60,0.76),0.403417,1.764455), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (800000000000000 : ℝ) with h16|h16
    · refine ⟨((400000000000000,-0.65,0.73),0.353059,1.733950), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (1600000000000000 : ℝ) with h17|h17
    · refine ⟨((800000000000000,-0.81,0.88),0.192737,1.883504), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (3200000000000000 : ℝ) with h18|h18
    · refine ⟨((1600000000000000,-0.66,0.86),0.342448,1.863109), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (6400000000000000 : ℝ) with h19|h19
    · refine ⟨((3200000000000000,-0.74,0.86),0.262189,1.862760), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (10000000000000000 : ℝ) with h20|h20
    · refine ⟨((6400000000000000,-0.73,0.66),0.271957,1.662450), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (20000000000000000 : ℝ) with h21|h21
    · refine ⟨((10000000000000000,-0.88,0.74),0.121821,1.742270), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (40000000000000000 : ℝ) with h22|h22
    · refine ⟨((20000000000000000,-0.87,0.70),0.131627,1.702016), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (80000000000000000 : ℝ) with h23|h23
    · refine ⟨((40000000000000000,-0.65,0.73),0.351454,1.731790), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (160000000000000000 : ℝ) with h24|h24
    · refine ⟨((80000000000000000,-0.82,0.77),0.181299,1.771591), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (320000000000000000 : ℝ) with h25|h25
    · refine ⟨((160000000000000000,-0.71,0.92),0.291160,1.921413), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (640000000000000000 : ℝ) with h26|h26
    · refine ⟨((320000000000000000,-0.78,0.71),0.221036,1.711256), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (1280000000000000000 : ℝ) with h27|h27
    · refine ⟨((640000000000000000,-0.94,0.82),0.060925,1.821117), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (2560000000000000000 : ℝ) with h28|h28
    · refine ⟨((1280000000000000000,-0.94,0.75),0.060826,1.750993), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    rcases le_or_gt x (5120000000000000000 : ℝ) with h29|h29
    · refine ⟨((2560000000000000000,-0.82,0.86),0.180737,1.860883), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
      all_goals norm_num at hx hx' ⊢ <;> linarith
    refine ⟨((5120000000000000000,-0.83,0.94),0.170658,1.940785), by simp [thetaCaps], ?_, ?_, by norm_num, by norm_num⟩
    all_goals norm_num at hx hx' ⊢ <;> linarith
  have h := theta_table_caps P T hp ha hb hx hx'
  exact ⟨(mul_le_mul_of_nonneg_right hlo hs).trans h.1, h.2.trans (mul_le_mul_of_nonneg_right hhi hs)⟩

/-- Exact-value (stronger than estimating roots separately) uncorrected C--P costs. -/
noncomputable def cpL (x : ℝ) :=
  Chebyshev.psi (root x 2) + Chebyshev.psi (root x 3) + Chebyshev.psi (root x 7)

noncomputable def cpU (x : ℝ) :=
  Chebyshev.psi (root x 2) + Chebyshev.psi (root x 3) + Chebyshev.psi (root x 5)

theorem nonzero_CP_gaps {x : ℝ} (hx : 20000000000 ≤ x) (hx' : x ≤ 40000000000) :
    Real.log 61 ≤ b x 5 - b x 6 ∧ Real.log 43 ≤ b x 6 - b x 7 := by
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h61l : (61 : ℝ) ≤ root x 5 :=
    (le_root_iff hx0 (by norm_num) (by decide)).mpr (by norm_num; linarith)
  have h61r : root x 6 < (61 : ℝ) :=
    (root_lt_iff hx0 (by norm_num) (by decide)).mpr (by norm_num; linarith)
  have h43l : (43 : ℝ) ≤ root x 6 :=
    (le_root_iff hx0 (by norm_num) (by decide)).mpr (by norm_num; linarith)
  have h43r : root x 7 < (43 : ℝ) :=
    (root_lt_iff hx0 (by norm_num) (by decide)).mpr (by norm_num; linarith)
  exact ⟨theta_gap_ge_log (root_nonneg hx0 6) (root_antitone hx1 (by decide) (by decide))
      (p := 61) (by decide) h61r h61l,
    theta_gap_ge_log (root_nonneg hx0 7) (root_antitone hx1 (by decide) (by decide))
      (p := 43) (by decide) h43r h43l⟩

theorem CP_strict_saving {x : ℝ} (hx : 20000000000 ≤ x) (hx' : x ≤ 40000000000) :
    cpL x + Real.log 61 ≤ Chebyshev.psi x - Chebyshev.theta x ∧
    Chebyshev.psi x - Chebyshev.theta x ≤ cpU x - Real.log 43 := by
  have hs := nonzero_CP_gaps hx hx'
  have h := corrected_CP (by linarith : 1 ≤ x)
  unfold cpL cpU
  constructor <;> linarith only [hs.1,hs.2,h.1,h.2]

/-- Even giving the uncorrected C--P route exact values at *all* its roots,
    the independent endpoint bound for the fixed witness has negative numerator. -/
theorem raw_CP_insufficient_fixed :
    (196578 : ℝ) - 0.75 * √(20000000000 : ℝ) - 0.64 * √(20000196578 : ℝ) +
      cpL 20000000000 - cpU 20000196578 < 0 := by
  let a : ℝ := 20000000000
  let z : ℝ := 20000196578
  change (196578 : ℝ) - 0.75*√a - 0.64*√z + cpL a - cpU z < 0
  have hl := (CP_strict_saving (x := a) (by norm_num [a]) (by norm_num [a])).1
  have hu := (CP_strict_saving (x := z) (by norm_num [z]) (by norm_num [z])).2
  have h := local_psi_eq (a := a) (z := z) (by norm_num [a])
    (by norm_num [a,z]) (by norm_num [z])
  have ha : 141421.35 ≤ √a := by
    rw [← Real.sqrt_sq (by norm_num : 0 ≤ (141421.35 : ℝ))]
    exact Real.sqrt_le_sqrt (by norm_num [a])
  have hz : 141422.05 ≤ √z := by
    rw [← Real.sqrt_sq (by norm_num : 0 ≤ (141422.05 : ℝ))]
    exact Real.sqrt_le_sqrt (by norm_num [z])
  have hlog2 : 2 < log (43 : ℝ) := by
    apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
    calc
      Real.exp 2 = (Real.exp 1)^2 := by
        simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 2
      _ ≤ (3 : ℝ)^2 := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le 2
      _ < 43 := by norm_num
  have hlog3 : 0 < log (61 : ℝ) := Real.log_pos (by norm_num)
  linarith only [hl,hu,h,ha,hz,hlog2,hlog3]

noncomputable def chU (L : ℝ) := L / 2 - Real.log L + Real.log (10 / Real.pi)
noncomputable def chBound (L : ℝ) :=
  158/1000 * L + (chU L ^ 2 - chU L / 3) / (2*Real.pi) + 181/1000
noncomputable def v (L : ℝ) := L / 2 - Real.log L
noncomputable def smoothEnvelope (j0 j1 L : ℝ) :=
  (v L ^ 2 + 2*j0*v L + 2*j1 + L)/(2*Real.pi) + 14/100
noncomputable def fastBound (L : ℝ) := smoothEnvelope (Real.log 2) (567/800) L
noncomputable def boxBound (L : ℝ) := smoothEnvelope (Real.log 2) (70871/100000) L
noncomputable def b5Bound (L : ℝ) := smoothEnvelope (831/1000) (287/500) L

def RecoveredCH : Prop :=
  ∀ (x : ℝ), Real.exp 34 ≤ x → |Chebyshev.psi x - x| ≤ chBound (Real.log x) * √x
def Box1 : Prop :=
  ∀ (x : ℝ), Real.exp 35 ≤ x → |Chebyshev.psi x - x| ≤ √x * fastBound (Real.log x)
def Box2 : Prop :=
  ∀ (x : ℝ), Real.exp 35 ≤ x → |Chebyshev.psi x - x| ≤ √x * boxBound (Real.log x)
def B5Psi : Prop :=
  ∀ (x : ℝ), Real.exp 35 ≤ x → |Chebyshev.psi x - x| ≤ √x * b5Bound (Real.log x)

noncomputable def F (x : ℝ) : ℝ :=
  if Real.exp 35 ≤ x then
    min (chBound (Real.log x)) (min (boxBound (Real.log x)) (min (fastBound (Real.log x)) (b5Bound (Real.log x))))
  else chBound (Real.log x)

theorem smooth_abs (C : RecoveredCH) (B₁ : Box1) (B₂ : Box2) (B₅ : B5Psi)
    {x : ℝ} (hx : Real.exp 34 ≤ x) :
    |Chebyshev.psi x - x| ≤ F x * √x := by
  unfold F
  split
  · rename_i h
    simp only [min_mul_of_nonneg _ _ (Real.sqrt_nonneg x), le_min_iff]
    exact ⟨C x hx, by simpa only [mul_comm] using B₂ x h,
      by simpa only [mul_comm] using B₁ x h, by simpa only [mul_comm] using B₅ x h⟩
  · exact C x hx

theorem F_le_CH (x : ℝ) : F x ≤ chBound (Real.log x) := by
  unfold F
  split <;> simp

theorem exp_nat_upper (n : ℕ) : Real.exp (n : ℝ) ≤ (3 : ℝ)^n := by
  simpa only [mul_one] using (show Real.exp ((n : ℝ) * 1) ≤ (3 : ℝ)^n by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le n)

theorem exp34_ge_1e14 : (10 : ℝ)^14 ≤ Real.exp 34 :=
  (show (10 : ℝ)^14 ≤ (27/10 : ℝ)^34 by norm_num).trans (exp_nat_lower 34)

theorem chU_bounds {L : ℝ} (hL : 34 ≤ L) : 0 ≤ chU L ∧ chU L ≤ L/2 - 2 := by
  have hL0 : 0 < L := by linarith
  have hp := Real.pi_pos
  have hpi := Real.pi_gt_three
  have hpi' := Real.pi_lt_d2
  have hlog : Real.log L ≤ L/2 := by
    have hs := Real.log_le_sub_one_of_pos (show 0 < L/2 by positivity)
    rw [Real.log_div (by positivity : L ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)] at hs
    linarith [Real.log_two_lt_d9]
  have h10 : 1 ≤ 10 / Real.pi := (le_div_iff₀ hp).mpr (by linarith)
  have hd : Real.log (L / (10 / Real.pi)) = Real.log L - Real.log (10 / Real.pi) :=
    Real.log_div hL0.ne' (by positivity)
  have hmul : (9 : ℝ) * 10 ≤ L * Real.pi := by
    have hl := mul_le_mul hL hpi.le (by norm_num : 0 ≤ (3 : ℝ)) hL0.le
    linarith
  have h9 : (9 : ℝ) ≤ L / (10 / Real.pi) := by
    apply (le_div_iff₀ (by positivity : 0 < (10 : ℝ) / Real.pi)).mpr
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hp).mpr hmul
  have h2 : 2 ≤ Real.log (L / (10 / Real.pi)) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    exact (show Real.exp 2 ≤ 9 by simpa only [Nat.cast_ofNat, show (3 : ℝ)^2 = 9 by norm_num] using exp_nat_upper 2).trans h9
  unfold chU
  constructor <;> linarith only [Real.log_nonneg h10,hlog,h2,hd]

theorem chBound_le_poly {L : ℝ} (hL : 34 ≤ L) : chBound L ≤ L^2 / 16 := by
  obtain ⟨hl,hu⟩ := chU_bounds hL
  have hL0 : 0 ≤ L := by linarith
  have hq : chU L ^ 2 - chU L / 3 ≤ L^2/4 := by
    nlinarith [mul_nonneg (show 0 ≤ L/2 - chU L by linarith)
      (show 0 ≤ L/2 + chU L by positivity)]
  have hp : 0 < 2*Real.pi := by positivity
  have hq' : (chU L ^ 2 - chU L / 3)/(2*Real.pi) ≤ L^2/24 := by
    apply (div_le_iff₀ hp).mpr
    have hpi := Real.pi_gt_three
    nlinarith [mul_nonneg (sq_nonneg L) (show 0 ≤ Real.pi - 3 by linarith)]
  unfold chBound
  nlinarith [mul_nonneg hL0 (show 0 ≤ L - 34 by linarith)]

theorem poly_le_exp_sixth {L : ℝ} (hL : 34 ≤ L) : L ^ 2 / 8 ≤ Real.exp (L/6) := by
  let t := L/6 - 5
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have h : 140 ≤ Real.exp 5 :=
    (show (140 : ℝ) ≤ (27/10 : ℝ)^5 by norm_num).trans (exp_nat_lower 5)
  have hq := Real.quadratic_le_exp_of_nonneg ht
  have hm := mul_le_mul h hq (show 0 ≤ 1+t+t^2/2 by positivity) (Real.exp_nonneg 5)
  rw [← Real.exp_add] at hm
  have hid : 5+t = L/6 := by dsimp [t]; ring
  have hid' : L = 6*t+30 := by dsimp [t]; ring
  rw [hid] at hm
  conv_lhs => rw [hid']
  nlinarith only [hm, ht, sq_nonneg t]

theorem root_exp {x : ℝ} (hx : 0 < x) {k : ℕ} :
    root x k = Real.exp (Real.log x / (k : ℝ)) := by
  rw [root, Real.rpow_def_of_pos hx]
  ring

theorem sqrt_times_exp_sixth {x : ℝ} (hx : 0 < x) :
    √x * Real.exp (Real.log x / 6) = (root x 3)^2 := by
  rw [← root_two, root_exp hx, root_exp hx, ← Real.exp_add, ← Real.exp_nat_mul]
  norm_num
  ring

theorem psi_global_cap (P : ButhePsi) (C : RecoveredCH) {y : ℝ} (hy : 64 ≤ y) :
    |Chebyshev.psi y - y| ≤ (root y 3)^2 / 2 := by
  have hy0 : 0 < y := by linarith
  have hy34 := exp_nat_upper 34
  have hys : 0 ≤ √y := Real.sqrt_nonneg _
  by_cases h : Real.exp 34 ≤ y
  · have hlog : 34 ≤ Real.log y := (Real.le_log_iff_exp_le hy0).mpr h
    have h1 := chBound_le_poly hlog
    have h2 := poly_le_exp_sixth hlog
    have h3 := C y h
    have h4 : chBound (Real.log y) ≤ Real.exp (Real.log y / 6) / 2 := by linarith
    calc
      _ ≤ chBound (Real.log y) * √y := h3
      _ ≤ (Real.exp (Real.log y / 6) / 2) * √y := mul_le_mul_of_nonneg_right h4 hys
      _ = _ := by rw [← sqrt_times_exp_sixth hy0]; ring
  · have hy' : y ≤ (10 : ℝ)^19 := by norm_num at hy34 ⊢; linarith
    have hh := P y (by linarith) hy'
    rw [abs_sub_comm] at hh
    have hroot : (2 : ℝ) ≤ root y 6 :=
      (le_root_iff hy0.le (by norm_num) (by decide)).mpr (by norm_num; exact hy)
    have hh' := mul_le_mul_of_nonneg_left hroot hys
    have he : √y * root y 6 = (root y 3)^2 := by
      rw [root_exp hy0]
      exact sqrt_times_exp_sixth hy0
    linarith only [hh, hh', he, hys]

theorem root_nested {x : ℝ} (hx : 0 ≤ x) (j k : ℕ) :
    root (root x j) k = root x (j*k) := by
  simp only [root]
  rw [← Real.rpow_mul hx, Nat.cast_mul, mul_inv_rev, mul_comm]

theorem cost_sqrt_global (P : ButhePsi) (C : RecoveredCH) {x : ℝ}
    (hx : (64 : ℝ)^3 ≤ x) :
    √x < Chebyshev.psi x - Chebyshev.theta x := by
  have hx0 : 0 ≤ x := by norm_num at hx; linarith
  have hx1 : 1 < x := by norm_num at hx; linarith
  have h3 : 64 ≤ root x 3 := (le_root_iff hx0 (by norm_num) (by decide)).mpr hx
  have h2 : 64 ≤ root x 2 := h3.trans (root_antitone hx1.le (by decide) (by decide))
  have hpsi2 := (abs_le.mp (psi_global_cap P C h2)).1
  have hpsi3 := (abs_le.mp (psi_global_cap P C h3)).1
  rw [root_nested hx0] at hpsi2 hpsi3
  norm_num only [Nat.reduceMul] at hpsi2 hpsi3
  have e2 : (root x 6)^2 = root x 3 := pow_root_reindex hx0 (k := 3) (d := 2) (by decide) (by decide)
  rw [e2] at hpsi2
  have h9 : 1 < root x 9 := (lt_root_iff hx0 zero_le_one (by decide)).mpr (by simpa using hx1)
  have hsq : (root x 9)^2 < root x 3 := by
    rw [← pow_root_reindex hx0 (k := 3) (d := 3) (by decide) (by decide)]
    have hm := mul_pos (show 0 < (root x 9)^2 by positivity) (sub_pos.mpr h9)
    nlinarith only [hm]
  have h := Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi hx0
  change cpL x ≤ _ at h
  unfold cpL at h
  rw [root_two] at hpsi2 h
  linarith only [hpsi2,hpsi3,h,Chebyshev.psi_nonneg (root x 7),hsq]

theorem pow_root_le_self {y : ℝ} (hy : 1 ≤ y) : (root y 3)^2 ≤ y := by
  have hy0 : 0 ≤ y := by linarith
  have hr : 1 ≤ root y 3 := (le_root_iff hy0 zero_le_one (by decide)).mpr (by simpa using hy)
  have he := root_pow hy0 (k := 3) (by decide)
  have hp := mul_nonneg (sq_nonneg (root y 3)) (show 0 ≤ root y 3 - 1 by linarith)
  nlinarith only [he,hp]

theorem global_cost_upper (P : ButhePsi) (C : RecoveredCH) {x : ℝ} (hx : (64 : ℝ)^5 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ √x + (7/2) * root x 3 := by
  have hx0 : 0 ≤ x := by norm_num at hx; linarith
  have hx1 : 1 ≤ x := by norm_num at hx; linarith
  have h5 : 64 ≤ root x 5 := (le_root_iff hx0 (by norm_num) (by decide)).mpr hx
  have hm53 := root_antitone hx1 (m := 3) (n := 5) (by decide) (by decide)
  have h3 : 64 ≤ root x 3 := h5.trans hm53
  have h2 : 64 ≤ root x 2 := h3.trans (root_antitone hx1 (by decide) (by decide))
  have hu2 := (abs_le.mp (psi_global_cap P C h2)).2
  have hu3 := (abs_le.mp (psi_global_cap P C h3)).2
  have hu5 := (abs_le.mp (psi_global_cap P C h5)).2
  rw [root_nested hx0] at hu2
  norm_num only [Nat.reduceMul] at hu2
  rw [show (root x 6)^2 = root x 3 from pow_root_reindex hx0 (k := 3) (d := 2) (by decide) (by decide)] at hu2
  have h := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  change Chebyshev.psi x - Chebyshev.theta x ≤ cpU x at h
  unfold cpU at h
  rw [root_two] at h hu2
  linarith only [h,hu2,hu3,hu5,hm53,pow_root_le_self (by linarith : 1 ≤ root x 3),
    pow_root_le_self (by linarith : 1 ≤ root x 5)]

theorem high_cost_upper (P : ButhePsi) (C : RecoveredCH) {x : ℝ} (hx : Real.exp 34 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 1.02*√x := by
  have hbig := exp34_ge_1e14.trans hx
  norm_num at hbig
  have h := global_cost_upper P C (x := x) (by norm_num; linarith)
  have h3 := root_ratio_le (show 0 ≤ x by linarith) (q := 200) (by norm_num)
    (k := 3) (by decide) (by norm_num; linarith)
  norm_num at h3
  linarith only [h,h3,Real.sqrt_nonneg x]

/-- Genuine unbounded one-sided extension; no extrapolation of the finite psi predicate. -/
theorem high_signed (P : ButhePsi) (C : RecoveredCH) (B₁ : Box1) (B₂ : Box2) (B₅ : B5Psi)
    {x : ℝ} (hx : Real.exp 34 ≤ x) :
    (1 - F x)*√x < x - Chebyshev.theta x ∧
    x - Chebyshev.theta x ≤ (F x + 1.02)*√x := by
  have hbig := exp34_ge_1e14.trans hx
  norm_num at hbig
  obtain ⟨hs,hs'⟩ := abs_le.mp (smooth_abs C B₁ B₂ B₅ hx)
  have hl := cost_sqrt_global P C (x := x) (by norm_num; linarith)
  have hu := high_cost_upper P C hx
  constructor <;> linarith only [hs,hs',hl,hu]

noncomputable def schoenCoeff (L : ℝ) := (L-2)*L/(8*Real.pi)

theorem ch_beats_schoenfeld {L : ℝ} (hL : 34 ≤ L) :
    chBound L + 1.02 < schoenCoeff L := by
  obtain ⟨hl,hu⟩ := chU_bounds hL
  have hh : chU L ^ 2 - chU L/3 ≤ (L/2-2)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ L/2-2-chU L by linarith)
      (show 0 ≤ L/2-2+chU L by linarith)]
  have hp : 0 < 2*Real.pi := by positivity
  have hc := mul_le_mul_of_nonneg_left Real.pi_lt_d2.le
    (show 0 ≤ (158/1000 * L + 1201/1000)*2 by positivity)
  have hc' : (158/1000 * L + 1201/1000)*(2*Real.pi) + (chU L ^ 2 - chU L/3) <
      (L-2)*L/4 := by nlinarith only [hh,hc,hL]
  have he : (L-2)*L/4/(2*Real.pi) = schoenCoeff L := by unfold schoenCoeff; ring
  rw [← he]
  apply (lt_div_iff₀ hp).mpr
  have hiden : ((chU L ^ 2-chU L/3)/(2*Real.pi))*(2*Real.pi) = chU L ^ 2-chU L/3 := by
    field_simp
  unfold chBound
  nlinarith only [hiden,hc']

theorem high_open_count (P : ButhePsi) (C : RecoveredCH) (B₁ : Box1) (B₂ : Box2) (B₅ : B5Psi)
    {a z : ℝ} (ha : Real.exp 34 ≤ a) (haz : a ≤ z) :
    (z-a - (F a-1)*√a - (F z+1.02)*√z) / Real.log z - 1 ≤ (openPrimes a z).card := by
  have ha0 : 0 ≤ a := (Real.exp_nonneg _).trans ha
  have hlog : 1 < z := by
    have hb := exp34_ge_1e14.trans (ha.trans haz)
    norm_num at hb
    linarith
  have hA := (high_signed P C B₁ B₂ B₅ ha).1
  have hB := (high_signed P C B₁ B₂ B₅ (ha.trans haz)).2
  have hC := theta_diff_le_open_card ha0 haz hlog
  have hD : z-a - (F a-1)*√a - (F z+1.02)*√z ≤ ((openPrimes a z).card+1)*Real.log z := by
    linarith only [hA,hB,hC]
  have hE := (div_le_iff₀ (Real.log_pos hlog)).mpr hD
  linarith only [hE]

theorem cp_row_costs (P : ButhePsi) {x : ℝ} (ha : 20000000000 ≤ x) (hb : x ≤ 40000000000) :
    0.99*√x ≤ cpL x ∧ cpU x ≤ 1.2*√x := by
  have hx : (10 : ℝ)^10 ≤ x := by norm_num; linarith
  have hx' : x ≤ (10 : ℝ)^38 := by norm_num; linarith
  have hx0 : 0 ≤ x := by linarith
  have e2 := buthe_root P hx hx' (k := 2) (by decide) (by decide)
  have e3 := buthe_root P hx hx' (k := 3) (by decide) (by decide)
  have e5 := buthe_root P hx hx' (k := 5) (by decide) (by decide)
  norm_num only [Nat.reduceMul, root_two] at e2 e3 e5
  have h3 := root_ratio_le hx0 (q := 10) (by norm_num) (k := 3) (by decide) (by norm_num; linarith)
  have h4 := root_ratio_le hx0 (q := 10) (by norm_num) (k := 4) (by decide) (by norm_num; linarith)
  have h5 := root_ratio_le hx0 (q := 10) (by norm_num) (k := 5) (by decide) (by norm_num; linarith)
  have h6 := root_ratio_le hx0 (q := 5) (by norm_num) (k := 6) (by decide) (by norm_num; linarith)
  have h10 := root_ratio_le hx0 (q := 2) (by norm_num) (k := 10) (by decide) (by norm_num; linarith)
  norm_num at h3 h4 h5 h6 h10
  unfold cpL cpU
  rw [root_two]
  constructor
  · linarith only [h4, e2.1, Chebyshev.psi_nonneg (root x 3), Chebyshev.psi_nonneg (root x 7), Real.sqrt_nonneg x]
  · linarith only [h3,h4,h5,h6,h10,e2.2,e3.2,e5.2,Real.sqrt_nonneg x]

theorem schLargeOnRow {x : ℝ} (hx : 20000000000 ≤ x) :
    1.95 ≤ schoenCoeff (Real.log x) := by
  have hL : 20 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).mpr
    ((exp_nat_upper 20).trans (by norm_num; linarith))
  unfold schoenCoeff
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [Real.pi_lt_four, sq_nonneg (Real.log x - 20)]

noncomputable def rawThetaLower (x : ℝ) : ℝ :=
  max (x - 1.95*√x) (max (x - schoenCoeff (Real.log x)*√x) (x - 0.64*√x - cpU x))
noncomputable def rawThetaUpper (x : ℝ) : ℝ :=
  min (x - 0.05*√x) (min (x + schoenCoeff (Real.log x)*√x) (x + 0.75*√x - cpL x))

/-- Strongest of the applicable uncorrected signed-theta endpoints (allowing
    exact C--P root values); both direct providers lose to C--P on this row. -/
theorem rawTheta_dominance (P : ButhePsi) {x : ℝ} (hx : 20000000000 ≤ x) (hx' : x ≤ 40000000000) :
    rawThetaLower x = x - 0.64*√x - cpU x ∧ rawThetaUpper x = x + 0.75*√x - cpL x := by
  obtain ⟨hl,hu⟩ := cp_row_costs P hx hx'
  have hs := Real.sqrt_nonneg x
  have hm := mul_le_mul_of_nonneg_right (schLargeOnRow hx) hs
  have C₁ : x - 1.95*√x ≤ x - 0.64*√x - cpU x := by linarith only [hu,hs]
  have C₂ : x - schoenCoeff (Real.log x)*√x ≤ x - 0.64*√x - cpU x := by linarith only [C₁,hm]
  have C₃ : x + 0.75*√x - cpL x ≤ x - 0.05*√x := by linarith only [hl,hs]
  have C₄ : x + 0.75*√x - cpL x ≤ x + schoenCoeff (Real.log x)*√x := by linarith only [C₃,hm,hs]
  simp only [rawThetaLower, rawThetaUpper, max_eq_right C₂, max_eq_right C₁, min_eq_right C₄, min_eq_right C₃,
    and_self]

theorem raw_portfolio_insufficient_fixed (P : ButhePsi) :
    rawThetaLower 20000196578 - rawThetaUpper 20000000000 < 0 := by
  rw [(rawTheta_dominance P (x := 20000196578) (by norm_num) (by norm_num)).1,
    (rawTheta_dominance P (x := 20000000000) (by norm_num) (by norm_num)).2]
  linarith only [raw_CP_insufficient_fixed]

theorem capped_theta_count (P : ButhePsi) (T : Table1) {a z : ℝ} (ha : 20000000000 ≤ a)
    (haz : a ≤ z) (hz : z ≤ 40000000000) :
    (z-a + 0.264253*√a - 1.662924*√z) / Real.log z - 1 ≤ (openPrimes a z).card := by
  have hmem : ((20000000000, -0.75, 0.64), 0.264253, 1.662924) ∈ thetaCaps := by simp [thetaCaps]
  have hA := theta_table_caps P T hmem ha (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith)
  have hB := theta_table_caps P T hmem (ha.trans haz) (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith)
  have hz1 : 1 < z := by linarith
  have hn := theta_diff_le_open_card (by linarith : 0 ≤ a) haz hz1
  dsimp at hA hB
  have he : z-a + 0.264253*√a - 1.662924*√z ≤ ((openPrimes a z).card+1)*Real.log z := by
    linarith only [hA.1,hB.2,hn]
  have he' := (div_le_iff₀ (Real.log_pos hz1)).mpr he
  linarith only [he']

theorem exp34_ge_power : (2718/1000 : ℝ)^34 ≤ Real.exp 34 := by
  have h : (2718/1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  simpa only [Nat.cast_ofNat, mul_one] using (show (2718/1000 : ℝ)^34 ≤ Real.exp ((34 : ℕ) * (1 : ℝ)) by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h 34)

theorem high_cost_upper_sharp (P : ButhePsi) (C : RecoveredCH) {x : ℝ} (hx : Real.exp 34 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 1.0038*√x := by
  have ht := exp34_ge_power.trans hx
  have hx0 : 0 ≤ x := (Real.exp_nonneg _).trans hx
  by_cases h : x ≤ (10 : ℝ)^38
  · have hx10 : (10 : ℝ)^10 ≤ x := by norm_num at ht ⊢; linarith
    have hR := (rho_loose P hx10 h).2
    have h3 := root_ratio_le hx0 (q := 288) (by norm_num) (k := 3) (by decide)
      ((show (288 : ℝ)^(2*3) ≤ (2718/1000 : ℝ)^34 by norm_num).trans ht)
    have h4 := root_ratio_le hx0 (q := 70) (by norm_num) (k := 4) (by decide)
      ((show (70 : ℝ)^(2*4) ≤ (2718/1000 : ℝ)^34 by norm_num).trans ht)
    have h5 := root_ratio_le hx0 (q := 29) (by norm_num) (k := 5) (by decide)
      ((show (29 : ℝ)^(2*5) ≤ (2718/1000 : ℝ)^34 by norm_num).trans ht)
    have h6 := root_ratio_le hx0 (q := 16) (by norm_num) (k := 6) (by decide)
      ((show (16 : ℝ)^(2*6) ≤ (2718/1000 : ℝ)^34 by norm_num).trans ht)
    have h10 := root_ratio_le hx0 (q := 5) (by norm_num) (k := 10) (by decide)
      ((show (5 : ℝ)^(2*10) ≤ (2718/1000 : ℝ)^34 by norm_num).trans ht)
    norm_num at h3 h4 h5 h6 h10
    linarith only [hR,h3,h4,h5,h6,h10,Real.sqrt_nonneg x]
  · push Not at h
    have hR := global_cost_upper P C (x := x) (by norm_num at h ⊢; linarith)
    have h3 := root_ratio_le hx0 (q := 1000000) (by norm_num) (k := 3) (by decide)
      (by norm_num at h ⊢; linarith)
    norm_num at h3
    linarith only [hR,h3,Real.sqrt_nonneg x]

theorem high_signed_sharp (P : ButhePsi) (C : RecoveredCH) (B₁ : Box1) (B₂ : Box2) (B₅ : B5Psi)
    {x : ℝ} (hx : Real.exp 34 ≤ x) :
    (1-F x)*√x < x - Chebyshev.theta x ∧
    x - Chebyshev.theta x ≤ (F x + 1.0038)*√x := by
  refine ⟨(high_signed P C B₁ B₂ B₅ hx).1, ?_⟩
  have h := (abs_le.mp (smooth_abs C B₁ B₂ B₅ hx)).1
  have hp := high_cost_upper_sharp P C hx
  linarith only [h,hp]

theorem high_open_count_sharp (P : ButhePsi) (C : RecoveredCH) (B₁ : Box1) (B₂ : Box2) (B₅ : B5Psi)
    {a z : ℝ} (ha : Real.exp 34 ≤ a) (haz : a ≤ z) :
    (z-a - (F a-1)*√a - (F z+1.0038)*√z) / Real.log z - 1 ≤ (openPrimes a z).card := by
  have hz1 : 1 < z := by
    have e := exp34_ge_1e14.trans (ha.trans haz)
    norm_num at e
    linarith
  have hA := (high_signed_sharp P C B₁ B₂ B₅ ha).1
  have hB := (high_signed_sharp P C B₁ B₂ B₅ (ha.trans haz)).2
  have hC := theta_diff_le_open_card ((Real.exp_nonneg _).trans ha) haz hz1
  have hD : z-a - (F a-1)*√a - (F z+1.0038)*√z ≤ ((openPrimes a z).card+1)*Real.log z := by
    linarith only [hA,hB,hC]
  have hE := (div_le_iff₀ (Real.log_pos hz1)).mpr hD
  linarith only [hE]

end SignedTheta

#print axioms SignedTheta.corrected_CP
#print axioms SignedTheta.cap_global
#print axioms SignedTheta.prime_1391
#print axioms SignedTheta.prime_1390173
#print axioms SignedTheta.fixed_window
#print axioms SignedTheta.raw_portfolio_insufficient_fixed
#print axioms SignedTheta.high_open_count_sharp
