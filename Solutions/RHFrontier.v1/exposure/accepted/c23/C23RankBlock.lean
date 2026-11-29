/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN controlled exposure participant C23; source-preserving integration
-/
import FrontierPrimitivePack
import FiniteLogBounds
import Mathlib.Tactic

set_option autoImplicit false
namespace RankBlock
open Real Finset
open IEANTN.PrimeWindows (primesBetween)
noncomputable section

def c : ℝ := 343827 / 160000
def d : ℝ := 189 / 40
def upper (x : ℝ) : ℝ := x + sqrt x * (c * log x - d)
def p (n : ℕ) : ℕ := Nat.nth Nat.Prime n
def piN (x : ℝ) : ℕ := Nat.primeCounting ⌊x⌋₊
def Good (x : ℝ) : Prop := sqrt x < ((primesBetween x (upper x)).card : ℝ)

theorem mem_window {a b : ℝ} {q : ℕ} :
    q ∈ primesBetween a b ↔ q.Prime ∧ a < (q : ℝ) ∧ (q : ℝ) < b := by
  constructor
  · intro h
    rcases Finset.mem_filter.mp h with ⟨hq, h⟩
    exact ⟨(Nat.mem_primesLE.mp hq).2, h.1, h.2⟩
  · rintro ⟨hq, ha, hb⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hb.le, hq⟩, ha, hb⟩

theorem mono_window {a b x y : ℝ} (ha : x ≤ a) (hb : b ≤ y) :
    primesBetween a b ⊆ primesBetween x y := by
  intro q hq
  obtain ⟨hq, hqa, hqb⟩ := mem_window.mp hq
  exact mem_window.mpr ⟨hq, ha.trans_lt hqa, hqb.trans_le hb⟩

theorem piN_at_prime (n : ℕ) : piN (p n) = n + 1 := by
  unfold piN
  rw [Nat.floor_natCast, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE, Nat.primesBelow_succ]
  simp [p, Nat.notMem_primesBelow, Nat.primesBelow_card_eq_primeCounting']

theorem piReal_at_prime (n : ℕ) :
    IEANTN.PrimeWindows.primeCounting (p n) = (n + 1 : ℕ) := by
  change (piN (p n) : ℝ) = _
  rw [piN_at_prime]

theorem start_lt_nth {x : ℝ} (m : ℕ) : x < (p (piN x + m) : ℝ) := by
  by_contra! h
  have hle := Nat.le_floor h
  have hmono := Nat.monotone_primeCounting hle
  have hp := piN_at_prime (piN x + m)
  have hh : piN (p (piN x + m)) = Nat.primeCounting (p (piN x + m)) := by simp [piN]
  rw [hh] at hp
  change Nat.primeCounting (p (piN x + m)) ≤ piN x at hmono
  omega

theorem nth_lt_iff {x y : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (p (piN x + m) : ℝ) < y ↔ m < (primesBetween x y).card := by
  let q := p (piN x + m)
  have hxq : x < (q : ℝ) := start_lt_nth m
  have hfloor : ⌊x⌋₊ ≤ q := by
    have h : (↑⌊x⌋₊ : ℝ) ≤ (q : ℝ) := (Nat.floor_le hx).trans hxq.le
    exact_mod_cast h
  constructor
  · intro h
    have hsub : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE q := Nat.primesLE_mono hfloor
    have hset : Nat.primesLE q \ Nat.primesLE ⌊x⌋₊ ⊆ primesBetween x y := by
      intro r hr
      obtain ⟨hr, hn⟩ := Finset.mem_sdiff.mp hr
      obtain ⟨hrq, hp⟩ := Nat.mem_primesLE.mp hr
      refine mem_window.mpr ⟨hp, ?_, ?_⟩
      · by_contra! h
        exact hn (Nat.mem_primesLE.mpr ⟨Nat.le_floor h, hp⟩)
      · exact (Nat.cast_le.mpr hrq).trans_lt h
    have hc := Finset.card_le_card hset
    rw [Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting] at hc
    have hq : Nat.primeCounting q = piN x + m + 1 := by
      simpa [q, piN] using piN_at_prime (piN x + m)
    rw [hq] at hc
    change piN x + m + 1 - piN x ≤ _ at hc
    omega
  · intro h
    by_contra! hn
    have hsub : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesBelow q := by
      intro r hr
      obtain ⟨hr, hp⟩ := Nat.mem_primesLE.mp hr
      refine Nat.mem_primesBelow.mpr ⟨?_, hp⟩
      exact_mod_cast ((Nat.cast_le.mpr hr).trans (Nat.floor_le hx)).trans_lt hxq
    have hset : primesBetween x y ⊆ Nat.primesBelow q \ Nat.primesLE ⌊x⌋₊ := by
      intro r hr
      obtain ⟨hp, hrx, hry⟩ := mem_window.mp hr
      refine Finset.mem_sdiff.mpr ⟨Nat.mem_primesBelow.mpr ⟨?_, hp⟩, ?_⟩
      · exact_mod_cast hry.trans_le hn
      · intro hh
        exact hrx.not_ge ((Nat.cast_le.mpr (Nat.mem_primesLE.mp hh).1).trans (Nat.floor_le hx))
    have hc := Finset.card_le_card hset
    rw [Finset.card_sdiff_of_subset hsub, Nat.primesBelow_card_eq_primeCounting',
      Nat.primesLE_card_eq_primeCounting] at hc
    change _ ≤ Nat.primeCounting' (Nat.nth Nat.Prime (piN x + m)) - piN x at hc
    rw [Nat.primeCounting'_nth_eq] at hc
    omega

theorem good_iff {x : ℝ} (hx : 0 ≤ x) :
    Good x ↔ (p (piN x + ⌊sqrt x⌋₊) : ℝ) < upper x := by
  rw [nth_lt_iff hx]
  exact (Nat.floor_lt (sqrt_nonneg x)).symm

theorem exp24_bridge (base : PrimeInterval.v4.optimized_strict_family) {x : ℝ}
    (hx : exp 24 ≤ x) : Good x := by
  have hl : 24 ≤ log x := (Real.le_log_iff_exp_le ((Real.exp_pos 24).trans_le hx)).2 hx
  have hl0 : 0 < log x := by linarith
  have hc : c - d / log x ∈ Set.Icc (103 / 100 : ℝ) 16 := by
    have ha : d / log x ≤ d / 24 := by
      exact div_le_div_of_nonneg_left (by norm_num [d]) (by norm_num) hl
    have hb : 0 ≤ d / log x := by unfold d; positivity
    constructor <;> dsimp [c, d] at * <;> norm_num at * <;> linarith
  have he : (8 / 9 : ℝ) * (c - d / log x) - 18203 / 20000 + (21 / 5) / log x = 1 := by
    dsimp [c, d]
    ring
  have hu : x + (c - d / log x) * sqrt x * log x = upper x := by
    unfold upper
    field_simp
  have h := base _ hc x hx
  rw [he, one_mul, hu] at h
  exact h

def budgetC (x r : ℝ) : ℝ :=
  max (103 / 100) ((9 / 8) * (r / sqrt x + 18203 / 20000) - d / log x)

def budgetUpper (x r : ℝ) : ℝ := x + budgetC x r * sqrt x * log x

theorem octic_budget (base : PrimeInterval.v4.optimized_strict_family)
    {x r : ℝ} (hx : exp 24 ≤ x) (hr : r ≤ sqrt x) :
    r < ((primesBetween x (budgetUpper x r)).card : ℝ) := by
  have hx0 : 0 < x := (exp_pos _).trans_le hx
  have hs : 0 < sqrt x := sqrt_pos.2 hx0
  have hl : 24 ≤ log x := (Real.le_log_iff_exp_le hx0).2 hx
  have hl0 : 0 < log x := by linarith
  let raw := (9 / 8) * (r / sqrt x + 18203 / 20000) - d / log x
  have hraw : raw ≤ budgetC x r := le_max_right _ _
  have hru : raw ≤ c := by
    have hh : r / sqrt x ≤ 1 := (div_le_iff₀ hs).2 (by linarith)
    have hn : 0 ≤ d / log x := by unfold d; positivity
    unfold raw c
    linarith
  have hc : budgetC x r ∈ Set.Icc (103 / 100 : ℝ) 16 :=
    ⟨le_max_left _ _, max_le (by norm_num) (hru.trans (by norm_num [c]))⟩
  have hrw : (8 / 9 * raw - 18203 / 20000 + (21 / 5) / log x) * sqrt x = r := by
    unfold raw d
    field_simp
    <;> ring
  have hh := base _ hc x hx
  have he : r ≤ (8 / 9 * budgetC x r - 18203 / 20000 + (21 / 5) / log x) * sqrt x := by
    have hw : (8 / 9 * raw - 18203 / 20000 + (21 / 5) / log x) ≤
        (8 / 9 * budgetC x r - 18203 / 20000 + (21 / 5) / log x) := by linarith
    exact hrw.symm.le.trans (mul_le_mul_of_nonneg_right hw hs.le)
  exact he.trans_lt hh

theorem octic_budget_index (base : PrimeInterval.v4.optimized_strict_family)
    {x : ℝ} (hx : exp 24 ≤ x) {m : ℕ} (hm : (m : ℝ) ≤ sqrt x) :
    x < (p (piN x + m) : ℝ) ∧ (p (piN x + m) : ℝ) < budgetUpper x m := by
  refine ⟨start_lt_nth m, (nth_lt_iff ((exp_pos _).le.trans hx) m).2 ?_⟩
  exact_mod_cast octic_budget base hx hm

theorem budgetUpper_le {x r : ℝ} (hx : exp 24 ≤ x) (hr : r ≤ sqrt x) :
    budgetUpper x r ≤ upper x := by
  have hx0 := (exp_pos _).trans_le hx
  have hs := sqrt_pos.2 hx0
  have hl : 24 ≤ log x := (Real.le_log_iff_exp_le hx0).2 hx
  have hp : 0 < log x := by linarith
  have h₁ : 103 / 100 ≤ c - d / log x := by
    have ha : d / log x ≤ d / 24 := div_le_div_of_nonneg_left (by norm_num [d]) (by norm_num) hl
    dsimp [c,d] at *
    linarith
  have h₂ : (9 / 8) * (r / sqrt x + 18203 / 20000) - d / log x ≤ c - d / log x := by
    have hh : r / sqrt x ≤ 1 := (div_le_iff₀ hs).2 (by linarith)
    unfold c
    linarith
  have hC : budgetC x r ≤ c - d / log x := max_le h₁ h₂
  have hC' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hs.le) hp.le
  have he : x + (c - d / log x) * sqrt x * log x = upper x := by
    unfold upper
    field_simp
  exact (add_le_add_right hC' x).trans_eq he

theorem log_lower_1024 {x : ℝ} (hx : 1024 ≤ x) : 69 / 10 ≤ log x := by
  have hl : log (1024 : ℝ) ≤ log x := Real.log_le_log (by norm_num) hx
  have he := Real.log_pow (2 : ℝ) 10
  norm_num at he
  linarith [Real.log_two_gt_d9]

theorem theta_to_open {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y < z)
    (hlog : 0 < log y) {r : ℝ}
    (hθlo : r * log y < Chebyshev.theta y - Chebyshev.theta x) :
    r < ((primesBetween x z).card : ℝ) := by
  let S := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
  have hsub : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE ⌊y⌋₊ := Nat.primesLE_mono (Nat.floor_mono hxy)
  have hθsum : Chebyshev.theta y - Chebyshev.theta x = ∑ q ∈ S, log (q : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
    exact (Finset.sum_sdiff_eq_sub (f := fun q : ℕ => log (q : ℝ)) hsub).symm
  have hθup : Chebyshev.theta y - Chebyshev.theta x ≤ (S.card : ℝ) * log y := by
    rw [hθsum]
    calc
      _ ≤ ∑ _q ∈ S, log y := by
        apply Finset.sum_le_sum
        intro q hq
        have h := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hq).1
        exact Real.log_le_log (by exact_mod_cast h.2.pos) ((Nat.cast_le.mpr h.1).trans
          (Nat.floor_le (hx.trans hxy)))
      _ = _ := by simp
  have hcard : r < (S.card : ℝ) := lt_of_mul_lt_mul_right (hθlo.trans_le hθup) hlog.le
  have hwindow : S ⊆ primesBetween x z := by
    intro q hq
    obtain ⟨hqy,hqx⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hqy,hp⟩ := Nat.mem_primesLE.mp hqy
    refine mem_window.mpr ⟨hp, ?_, ?_⟩
    · by_contra! h
      exact hqx (Nat.mem_primesLE.mpr ⟨Nat.le_floor h, hp⟩)
    · exact ((Nat.cast_le.mpr hqy).trans (Nat.floor_le (hx.trans hxy))).trans_lt hyz
  exact hcard.trans_le (by exact_mod_cast Finset.card_le_card hwindow)

def tightCap : ℝ := 10^19 - 146000000000
def narrow (x : ℝ) : ℝ := x + (663 / 500) * sqrt x * log x
def efficient (x : ℝ) : ℝ := x + sqrt x * (log x + 2.365)

theorem log_ten_bound : log 10 ≤ 44 / 19 := by
  have h := (RHFrontier.FinitePsiPV.LogBounds.logLower_spec 10 (by decide) (by decide)).2
  have hnum : RHFrontier.FinitePsiPV.Model.logLower 10 = 2302585056 := by decide +kernel
  rw [hnum, Nat.cast_ofNat, Nat.cast_ofNat] at h
  linarith

theorem log1423_bounds : (7.26 : ℝ) ≤ log 1423 ∧ log 1423 ≤ 7.261 := by
  have h := RHFrontier.FinitePsiPV.LogBounds.logLower_spec 1423 (by decide) (by decide)
  have hnum : RHFrontier.FinitePsiPV.Model.logLower 1423 = 7260522488 := by decide +kernel
  rw [hnum, Nat.cast_ofNat, Nat.cast_ofNat] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem log_le_tighter_sqrt {x : ℝ} (hx : 1423 ≤ x) : log x ≤ 0.193 * sqrt x := by
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < sqrt x := Real.sqrt_pos.2 hx0
  have hs : (37.7 : ℝ) ≤ sqrt x := (Real.le_sqrt (by norm_num) hx0.le).2 (by norm_num; linarith)
  have hs' : (37.7 : ℝ) ≤ sqrt 1423 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hlog := log_le_log (show 0 < (37.7 : ℝ) by norm_num) hs'
  rw [Real.log_sqrt (by norm_num)] at hlog
  have ht := Real.log_le_sub_one_of_pos (show 0 < sqrt x / 37.7 by positivity)
  rw [Real.log_div hs0.ne' (by norm_num), Real.log_sqrt hx0.le] at ht
  have h1423 := log1423_bounds.2
  have hh : 2 * log 37.7 ≤ 7.261 := by linarith only [h1423, hlog]
  have ht' : log x ≤ 7.261 + 2 * (sqrt x / 37.7) - 2 := by linarith only [ht, hh]
  have hcoef : (0 : ℝ) ≤ 0.193 - 2 / 37.7 := by norm_num
  have hm := mul_le_mul_of_nonneg_left hs hcoef
  have he : (2 : ℝ) * (sqrt x / 37.7) = (2 / 37.7) * sqrt x := by ring
  rw [he] at ht'
  linarith only [ht', hm]

theorem log_ratio_bound : log 1.121 ≤ (0.1143 : ℝ) := by
  have ha := (RHFrontier.FinitePsiPV.LogBounds.logLower_spec 1121 (by decide) (by decide)).2
  have hb := (RHFrontier.FinitePsiPV.LogBounds.logLower_spec 1000 (by decide) (by decide)).1
  have hna : RHFrontier.FinitePsiPV.Model.logLower 1121 = 7021976314 := by decide +kernel
  have hnb : RHFrontier.FinitePsiPV.Model.logLower 1000 = 6907755172 := by decide +kernel
  rw [hna, Nat.cast_ofNat, Nat.cast_ofNat] at ha
  rw [hnb, Nat.cast_ofNat, Nat.cast_ofNat] at hb
  rw [show (1.121 : ℝ) = 1121 / 1000 by norm_num,
    Real.log_div (by norm_num) (by norm_num)]
  linarith

theorem buthe_efficient (hu : Buthe.v1.theorem_2_theta) (hl : Buthe.v1.theorem_2_theta_lower)
    {x : ℝ} (hx : 1423 ≤ x) (hX : efficient x ≤ 10^19) :
    sqrt x < ((primesBetween x (efficient x)).card : ℝ) := by
  let y := efficient x - 1 / 128
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hs : (37.7 : ℝ) ≤ sqrt x := (Real.le_sqrt (by norm_num) hx0).2 (by norm_num; linarith)
  have hs0 : 0 ≤ sqrt x := by positivity
  have hlx := log1423_bounds.1.trans (Real.log_le_log (by norm_num) hx)
  have hxy : x ≤ y := by
    dsimp [y, efficient]
    nlinarith [mul_le_mul_of_nonneg_left hlx hs0]
  have hy1 : 1 < y := by linarith
  have hyy : y ≤ 1.256 * x := by
    have hb := log_le_tighter_sqrt hx
    have hcoef : log x + 2.365 ≤ 1.256 * sqrt x - sqrt x := by linarith only [hb,hs]
    have hm := mul_le_mul_of_nonneg_left hcoef hs0
    dsimp [y, efficient]
    nlinarith [Real.sq_sqrt hx0]
  have hcap : y ≤ 10 ^ (19 : ℕ) := by dsimp [y]; linarith
  have hcapx := hxy.trans hcap
  have hroot : sqrt y ≤ 1.121 * sqrt x := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · rw [mul_pow, Real.sq_sqrt hx0]
      linarith
  have hly : log y ≤ log x + 0.2286 := by
    have hxpos := Real.sqrt_pos.2 (show 0 < x by linarith)
    have hypos := Real.sqrt_pos.2 (show 0 < y by linarith)
    have hp := Real.log_le_log hypos hroot
    rw [Real.log_sqrt (by linarith), Real.log_mul (by norm_num) hxpos.ne',
      Real.log_sqrt hx0] at hp
    linarith [log_ratio_bound]
  have hθlo : sqrt x * log y < Chebyshev.theta y - Chebyshev.theta x := by
    have h1 := hu y (hx.trans hxy) hcap
    have h2 := hl x hx1 hcapx
    have h3 := mul_le_mul_of_nonneg_left hly hs0
    dsimp [y, efficient] at *
    linarith
  exact theta_to_open hx0 hxy (by dsimp [y]; linarith) (Real.log_pos hy1) hθlo

theorem narrow_lt_upper {x : ℝ} (hx : 1423 ≤ x) : narrow x < upper x := by
  have hl := log_lower_1024 (by linarith : 1024 ≤ x)
  have h : (663 / 500) * log x < c * log x - d := by dsimp [c,d]; linarith
  have hm := mul_lt_mul_of_pos_left h (Real.sqrt_pos.2 (by linarith : 0 < x))
  unfold narrow upper
  linarith

theorem buthe_efficient_to_cap (hu : Buthe.v1.theorem_2_theta) (hl : Buthe.v1.theorem_2_theta_lower)
    {x : ℝ} (hx : 1423 ≤ x) (hX : x ≤ tightCap) :
    sqrt x < ((primesBetween x (efficient x)).card : ℝ) := by
  rcases le_or_gt (efficient x) (10^19) with h | h
  · exact buthe_efficient hu hl hx h
  let y : ℝ := 10^19
  have hx0 : 0 ≤ x := by linarith
  have hyx : x ≤ y := by dsimp [tightCap] at hX; dsimp [y]; linarith
  have hy1 : 1 < y := by norm_num [y]
  have hly : log y ≤ 44 := by
    unfold y
    rw [Real.log_pow]
    norm_num
    linarith [log_ten_bound]
  have hs : sqrt y ≤ 3163000000 := (Real.sqrt_le_iff).2 (by norm_num [y])
  have hsx := (Real.sqrt_le_sqrt hyx).trans hs
  have hmul := mul_le_mul hsx hly (Real.log_nonneg hy1.le) (by norm_num)
  have hθlo : sqrt x * log y < Chebyshev.theta y - Chebyshev.theta x := by
    have h1 := hu y (hx.trans hyx) le_rfl
    have h2 := hl x (by linarith) hyx
    have hs0 := sqrt_nonneg x
    have hd : 146000000000 ≤ y-x := by
      dsimp [y, tightCap] at *
      linarith only [hX]
    have hup : sqrt x * log y ≤ 139172000000 := hmul.trans_eq (by norm_num)
    have herr : (1.95 : ℝ) * sqrt y ≤ 6167850000 := by
      calc
        _ ≤ (1.95 : ℝ) * 3163000000 := mul_le_mul_of_nonneg_left hs (by norm_num)
        _ = _ := by norm_num
    have hlow : y - 6167850000 ≤ Chebyshev.theta y := sub_le_comm.mp (h1.trans herr)
    have hhigh : Chebyshev.theta x ≤ x := sub_nonneg.mp
      ((mul_nonneg (by norm_num) hs0).trans h2.le)
    have hlo : 139832150000 ≤ Chebyshev.theta y - Chebyshev.theta x := by
      calc
        139832150000 = (146000000000 : ℝ) - 6167850000 := by norm_num
        _ ≤ (y-x) - 6167850000 := sub_le_sub_right hd _
        _ = (y-6167850000) - x := by ring
        _ ≤ _ := sub_le_sub hlow hhigh
    exact hup.trans_lt ((by norm_num : (139172000000 : ℝ) < 139832150000).trans_le hlo)
  exact theta_to_open hx0 hyx h (Real.log_pos hy1) hθlo

theorem efficient_le_narrow {x : ℝ} (hx : 1423 ≤ x) : efficient x ≤ narrow x := by
  have hlx := log1423_bounds.1.trans (Real.log_le_log (by norm_num) hx)
  have hc : log x + 2.365 ≤ (663 / 500) * log x := by linarith
  have hh := mul_le_mul_of_nonneg_left hc (sqrt_nonneg x)
  unfold narrow efficient
  linarith

theorem buthe_narrow_to_cap (hu : Buthe.v1.theorem_2_theta) (hl : Buthe.v1.theorem_2_theta_lower)
    {x : ℝ} (hx : 1423 ≤ x) (hX : x ≤ tightCap) :
    sqrt x < ((primesBetween x (narrow x)).card : ℝ) := by
  have h := buthe_efficient_to_cap hu hl hx hX
  exact h.trans_le (by exact_mod_cast Finset.card_le_card (mono_window le_rfl (efficient_le_narrow hx)))

theorem buthe_bridge (hu : Buthe.v1.theorem_2_theta) (hl : Buthe.v1.theorem_2_theta_lower)
    {x : ℝ} (hx : 1423 ≤ x) (hX : x ≤ tightCap) : Good x := by
  have h := buthe_narrow_to_cap hu hl hx hX
  exact h.trans_le (by exact_mod_cast Finset.card_le_card (mono_window le_rfl (narrow_lt_upper hx).le))

theorem exp24_lt_cap : exp 24 ≤ tightCap := by
  rw [show (24 : ℝ) = (24 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
  calc
    _ ≤ (3 : ℝ)^24 := by gcongr; linarith [Real.exp_one_lt_d9]
    _ ≤ _ := by norm_num [tightCap]


open RHFrontier.FinitePsiPV.Model (logLower)

structure Width where
  a : ℕ
  plus : ℕ
  minus : ℕ
  d : ℕ

def Width.real (w : Width) (x : ℝ) : ℝ :=
  x + sqrt x * ((w.a : ℝ) * log x + w.plus - w.minus) / w.d

def Width.scaleDen (w : Width) : ℕ := w.d * 1000000000000
def Width.scaledLog (w : Width) (a : ℕ) : ℕ :=
  w.a * logLower a + w.plus * 1000000000 - w.minus * 1000000000
def Width.widthNum (w : Width) (n : ℕ) : ℕ := Nat.sqrt (n * 1000000) * w.scaledLog n
def Width.intEnd (w : Width) (n : ℕ) : ℕ := n + (w.widthNum n - 1) / w.scaleDen

def original : Width := ⟨343827,0,756000,160000⟩
def finiteNarrow : Width := ⟨663,0,0,500⟩
def finiteEfficient : Width := ⟨1000,2365,0,1000⟩

theorem original_real (x : ℝ) : original.real x = upper x := by
  unfold Width.real original upper c d
  norm_num
  ring

theorem finiteNarrow_real (x : ℝ) : finiteNarrow.real x = narrow x := by
  unfold Width.real finiteNarrow narrow
  norm_num
  ring

theorem finiteEfficient_real (x : ℝ) : finiteEfficient.real x = efficient x := by
  unfold Width.real finiteEfficient efficient
  norm_num
  ring

theorem logfactor_lower {w : Width} {a : ℕ} {x : ℝ} (ha : 2 ≤ a) (ha' : a ≤ 16383)
    (hpos : 0 < w.scaledLog a) (hx : (a : ℝ) ≤ x) :
    (w.scaledLog a : ℝ) / 1000000000 ≤ (w.a : ℝ) * log x + w.plus - w.minus := by
  have h := (RHFrontier.FinitePsiPV.LogBounds.logLower_spec a ha ha').1
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hl := Real.log_le_log ha0 hx
  have hh := mul_le_mul_of_nonneg_left (h.trans hl) (Nat.cast_nonneg w.a)
  unfold Width.scaledLog at hpos ⊢
  rw [Nat.cast_sub (by omega)]
  push_cast
  linarith

theorem intEnd_lt_real {w : Width} {a : ℕ} {x : ℝ} (hw : 0 < w.d) (ha : 2 ≤ a)
    (ha' : a ≤ 16383) (hpos : 0 < w.widthNum a) (hx : (a : ℝ) ≤ x) :
    (w.intEnd a : ℝ) < w.real x := by
  have hwR : (0 : ℝ) < w.d := by exact_mod_cast hw
  have hpos' : 0 < w.scaledLog a := Nat.pos_of_ne_zero (by
    intro hz
    simp [Width.widthNum, hz] at hpos)
  have hnum : (w.widthNum a : ℝ) / (w.scaleDen : ℝ) ≤
      sqrt x * ((w.a : ℝ) * log x + w.plus - w.minus) / w.d := by
    have hs : (Nat.sqrt (a * 1000000) : ℝ) / 1000 ≤ sqrt x := by
      have hsq := Nat.sqrt_le (a * 1000000)
      have hsqr : (Nat.sqrt (a * 1000000) : ℝ)^2 ≤ (a : ℝ) * 1000000 := by
        rw [pow_two]
        exact_mod_cast hsq
      have hx0 : 0 ≤ x := (Nat.cast_nonneg a).trans hx
      apply (Real.le_sqrt (by positivity) hx0).2
      rw [div_pow]
      apply (div_le_iff₀ (by norm_num)).2
      norm_num
      exact hsqr.trans (mul_le_mul_of_nonneg_right hx (by norm_num))
    have hh := logfactor_lower ha ha' hpos' hx
    have hn : 0 ≤ (w.scaledLog a : ℝ) / 1000000000 :=
      div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have hm := mul_le_mul hs hh hn (sqrt_nonneg _)
    unfold Width.widthNum Width.scaleDen
    push_cast
    calc
      _ = (((Nat.sqrt (a * 1000000) : ℝ) / 1000) *
            ((w.scaledLog a : ℝ) / 1000000000)) / w.d := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hm hwR.le
  have hh : ((w.widthNum a - 1) / w.scaleDen) * w.scaleDen ≤ w.widthNum a - 1 :=
    Nat.div_mul_le_self _ _
  have hlt : (((w.widthNum a - 1) / w.scaleDen : ℕ) : ℝ) <
      (w.widthNum a : ℝ) / (w.scaleDen : ℝ) := by
    apply (lt_div_iff₀ (by unfold Width.scaleDen; push_cast; positivity)).2
    exact_mod_cast (show (w.widthNum a - 1) / w.scaleDen * w.scaleDen < w.widthNum a by omega)
  unfold Width.intEnd Width.real
  push_cast
  linarith

theorem le_bound_of_index {b j : ℕ} (hj : j < Nat.primeCounting b) :
    p j ≤ b := by
  by_contra! h
  have hm := Nat.monotone_primeCounting' (show b + 1 ≤ p j by omega)
  change Nat.primeCounting b ≤ Nat.primeCounting' (Nat.nth Nat.Prime j) at hm
  rw [Nat.primeCounting'_nth_eq] at hm
  omega

theorem floor_sqrt_le_of_lt_succ {b : ℕ} {x : ℝ} (hx : x < (b : ℝ) + 1) :
    ⌊sqrt x⌋₊ ≤ Nat.sqrt b := by
  have h := Nat.lt_succ_sqrt b
  have hsq : (b : ℝ) + 1 ≤ ((Nat.sqrt b : ℝ) + 1)^2 := by
    rw [pow_two]
    exact_mod_cast (Nat.succ_le_of_lt h)
  have hl : sqrt x < (Nat.sqrt b : ℝ) + 1 := (Real.sqrt_lt' (by positivity)).2 (hx.trans_le hsq)
  have hf := (Nat.floor_lt (sqrt_nonneg _)).2 (show sqrt x < ((Nat.sqrt b + 1 : ℕ) : ℝ) by exact_mod_cast hl)
  omega

def fastPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (Nat.sqrt n + 1)).all
    (fun j => decide (j < 2) || decide (n % j ≠ 0))

theorem fastPrime_spec (n : ℕ) : fastPrime n = true ↔ n.Prime := by
  simp only [fastPrime, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq, Nat.prime_def_le_sqrt, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨h, H⟩
    exact ⟨h, fun j hj hj' => (H j (by omega)).resolve_left (by omega)⟩
  · rintro ⟨h, H⟩
    refine ⟨h, fun j hj => ?_⟩
    by_cases hj' : j < 2
    · exact Or.inl hj'
    · exact Or.inr (H j (by omega) (by omega))

def fastPi (n : ℕ) : ℕ := (List.range (n + 1)).countP fastPrime

theorem fastPi_spec (n : ℕ) : fastPi n = Nat.primeCounting n := by
  have h : fastPrime = (fun p : ℕ => decide p.Prime) := by
    funext p
    exact Bool.eq_iff_iff.mpr (by simp [fastPrime_spec])
  rw [fastPi, h]
  rfl

def CellOK (w : Width) (loss a b : ℕ) : Prop :=
    0 < w.d ∧ 2 ≤ a ∧ a ≤ 16383 ∧ 0 < w.widthNum a ∧
    fastPi b + (Nat.sqrt b - loss) < fastPi (w.intEnd a)

instance instDecCellOK (w : Width) (loss a b : ℕ) : Decidable (CellOK w loss a b) := by
  unfold CellOK
  infer_instance

def Indexed (loss : ℕ) (x : ℝ) : Prop :=
  (p (piN x + (⌊sqrt x⌋₊ - loss)) : ℝ) < upper x

theorem indexed_zero {x : ℝ} (hx : 0 ≤ x) : Indexed 0 x ↔ Good x := by
  simpa [Indexed] using (good_iff hx).symm

theorem cell_indexed {w : Width} {loss a b : ℕ} (hc : CellOK w loss a b) {x : ℝ}
    (hxa : (a : ℝ) ≤ x) (hxb : x < (b : ℝ) + 1) :
    (p (piN x + (⌊sqrt x⌋₊ - loss)) : ℝ) < w.real x := by
  have hx : 0 ≤ x := (by positivity : (0 : ℝ) ≤ a).trans hxa
  have hf : ⌊x⌋₊ ≤ b := by
    have hn := (Nat.floor_lt hx).2 (show x < ((b + 1 : ℕ) : ℝ) by exact_mod_cast hxb)
    omega
  have hcpi := hc.2.2.2.2
  simp only [fastPi_spec] at hcpi
  have hs := Nat.sub_le_sub_right (floor_sqrt_le_of_lt_succ hxb) loss
  have hj : piN x + (⌊sqrt x⌋₊ - loss) < Nat.primeCounting (w.intEnd a) :=
    (Nat.add_le_add (Nat.monotone_primeCounting hf) hs).trans_lt hcpi
  exact (Nat.cast_le.mpr (le_bound_of_index hj)).trans_lt
    (intEnd_lt_real hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hxa)

/-- Check every cell [start,end) and the final endpoint. Both prime counts are
recomputed from the proved complete prime test; the list of cuts is untrusted. -/
def chain (w : Width) (loss start stop : ℕ) : List ℕ → Bool
  | [] => decide (start = stop)
  | b :: bs => decide (start < b ∧ CellOK w loss start (b - 1)) && chain w loss b stop bs

theorem chain_sound {w : Width} {loss start stop : ℕ} {bs : List ℕ}
    (h : chain w loss start stop bs = true) {x : ℝ}
    (hs : (start : ℝ) ≤ x) (ht : x < (stop : ℝ)) :
    (p (piN x + (⌊sqrt x⌋₊ - loss)) : ℝ) < w.real x := by
  induction bs generalizing start with
  | nil =>
    have h' : start = stop := by simpa [chain] using h
    rw [h'] at hs
    exact (ht.not_ge hs).elim
  | cons b bs ih =>
    have h' : (start < b ∧ CellOK w loss start (b - 1)) ∧ chain w loss b stop bs = true := by
      simpa only [chain, Bool.and_eq_true, decide_eq_true_eq] using h
    by_cases hxb : (b : ℝ) ≤ x
    · exact ih h'.2 hxb
    · have hb : 1 ≤ b := by omega
      apply cell_indexed h'.1.2 hs
      rw [Nat.cast_sub hb]
      push_cast
      linarith

theorem original_chain_sound {loss start stop : ℕ} {bs : List ℕ}
    (h : chain original loss start stop bs = true) {x : ℝ}
    (hs : (start : ℝ) ≤ x) (ht : x < (stop : ℝ)) : Indexed loss x := by
  unfold Indexed
  rw [← original_real]
  exact chain_sound h hs ht

def strongCuts : List ℕ :=
  [157,167,173,179,191,199,211,225,233,241,256,269,281,293,313,337,367,397,
   421,443,484,523,571,617,661,719,773,839,919,997,1089,1156,1249,1373,1423]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem strongCuts_checked : chain original 0 153 1423 strongCuts = true := by decide +kernel

theorem small_from_153 {x : ℝ} (hx : 153 ≤ x) (hy : x < 1423) : Good x := by
  exact (indexed_zero (by linarith)).1 (original_chain_sound strongCuts_checked hx hy)

def narrowCuts : List ℕ := [1051, 1097, 1129, 1181, 1249, 1307, 1399, 1423]
def efficientCuts : List ℕ := [109, 127, 144, 163, 181, 199, 225, 241, 263, 283, 307, 337, 373, 401, 431, 461, 499, 547, 593, 625, 661, 719, 761, 811, 877, 937, 997, 1051, 1097, 1129, 1181, 1249, 1307, 1399, 1423]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem narrowCuts_checked : chain finiteNarrow 0 1000 1423 narrowCuts = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem efficientCuts_checked : chain finiteEfficient 0 100 1423 efficientCuts = true := by decide +kernel

theorem narrow_from_1000 (hu : Buthe.v1.theorem_2_theta) (hl : Buthe.v1.theorem_2_theta_lower)
    {x : ℝ} (hx : 1000 ≤ x) (hX : x ≤ tightCap) :
    sqrt x < ((primesBetween x (narrow x)).card : ℝ) := by
  rcases lt_or_ge x 1423 with h | h
  · have h0 : 0 ≤ x := by linarith
    have hindex := chain_sound narrowCuts_checked hx h
    rw [finiteNarrow_real, Nat.sub_zero, nth_lt_iff h0] at hindex
    exact (Nat.floor_lt (sqrt_nonneg x)).1 hindex
  · exact buthe_narrow_to_cap hu hl h hX

theorem efficient_from_100 (hu : Buthe.v1.theorem_2_theta) (hl : Buthe.v1.theorem_2_theta_lower)
    {x : ℝ} (hx : 100 ≤ x) (hX : x ≤ tightCap) :
    sqrt x < ((primesBetween x (efficient x)).card : ℝ) := by
  rcases lt_or_ge x 1423 with h | h
  · have h0 : 0 ≤ x := by linarith
    have hindex := chain_sound efficientCuts_checked hx h
    rw [finiteEfficient_real, Nat.sub_zero, nth_lt_iff h0] at hindex
    exact (Nat.floor_lt (sqrt_nonneg x)).1 hindex
  · exact buthe_efficient_to_cap hu hl h hX

/-- Independent finite-range extension: the analytic tail is not used. -/
theorem good_to_cap (hu : Buthe.v1.theorem_2_theta) (hl : Buthe.v1.theorem_2_theta_lower)
    {x : ℝ} (hx : 153 ≤ x) (hy : x ≤ tightCap) : Good x := by
  rcases lt_or_ge x 1423 with h | h
  · exact small_from_153 hx h
  · exact buthe_bridge hu hl h hy

/-- Splice to the unchanged original octic result in its actual available range. -/
theorem good_from_153 (base : PrimeInterval.v4.optimized_strict_family)
    (hu : Buthe.v1.theorem_2_theta) (hl : Buthe.v1.theorem_2_theta_lower)
    {x : ℝ} (hx : 153 ≤ x) : Good x := by
  rcases le_or_gt (Real.exp 24) x with h | h
  · exact exp24_bridge base h
  · exact good_to_cap hu hl hx (h.le.trans exp24_lt_cap)

theorem rank_from_153 (base : PrimeInterval.v4.optimized_strict_family)
    (hu : Buthe.v1.theorem_2_theta) (hl : Buthe.v1.theorem_2_theta_lower)
    {x : ℝ} (hx : 153 ≤ x) {m : ℕ} (hm : (m : ℝ) ≤ sqrt x) :
    x < (p (piN x + m) : ℝ) ∧ (p (piN x + m) : ℝ) < upper x := by
  refine ⟨start_lt_nth m, (nth_lt_iff (by linarith) m).2 ?_⟩
  exact_mod_cast hm.trans_lt (good_from_153 base hu hl hx)

theorem at_prime_from_153 (base : PrimeInterval.v4.optimized_strict_family)
    (hu : Buthe.v1.theorem_2_theta) (hl : Buthe.v1.theorem_2_theta_lower)
    (n m : ℕ) (hx : 153 ≤ (p n : ℝ)) (hm : (m : ℝ) ≤ sqrt (p n)) (hm0 : 0 < m) :
    (p n : ℝ) < (p (n + m) : ℝ) ∧ (p (n + m) : ℝ) < upper (p n) := by
  have hm' : ((m - 1 : ℕ) : ℝ) ≤ sqrt (p n) :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hm
  have h := rank_from_153 base hu hl hx hm'
  rwa [piN_at_prime, show n + 1 + (m - 1) = n + m by omega] at h

theorem upper_expanded (x : ℝ) :
    upper x = x + (343827 / 160000) * sqrt x * log x - (189 / 40) * sqrt x := by
  unfold upper c d
  ring

theorem count_open {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    (primesBetween x y).card + piN x = Nat.primeCounting' ⌈y⌉₊ := by
  have hsub : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesBelow ⌈y⌉₊ := by
    intro q hq
    obtain ⟨hq, hp⟩ := Nat.mem_primesLE.mp hq
    exact Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr
      (((Nat.cast_le.mpr hq).trans (Nat.floor_le hx)).trans_lt hxy), hp⟩
  have heq : primesBetween x y = Nat.primesBelow ⌈y⌉₊ \ Nat.primesLE ⌊x⌋₊ := by
    ext q
    rw [mem_window, Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesLE, Nat.lt_ceil]
    have he : q ≤ ⌊x⌋₊ ↔ (q : ℝ) ≤ x := ⟨fun h => (Nat.cast_le.mpr h).trans (Nat.floor_le hx), Nat.le_floor⟩
    rw [he]
    constructor
    · rintro ⟨hp,ha,hb⟩
      exact ⟨⟨hb,hp⟩, fun h => ha.not_ge h.1⟩
    · rintro ⟨⟨hb,hp⟩,h⟩
      exact ⟨hp, lt_of_not_ge (fun ha => h ⟨ha,hp⟩), hb⟩
  rw [heq, Finset.card_sdiff_of_subset hsub, Nat.primesBelow_card_eq_primeCounting',
    Nat.primesLE_card_eq_primeCounting]
  unfold piN
  exact Nat.sub_add_cancel (by
    simpa only [piN, Nat.primesLE_card_eq_primeCounting, Nat.primesBelow_card_eq_primeCounting']
      using Finset.card_le_card hsub)

def weakCuts : List ℕ := [121,131,139,149,151,153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem weakCuts_checked : chain original 1 115 153 weakCuts = true := by decide +kernel

theorem indexed_mono_loss {x : ℝ} {l L : ℕ} (hl : l ≤ L)
    (h : Indexed l x) : Indexed L x := by
  unfold Indexed at *
  have ha : piN x + (⌊sqrt x⌋₊ - L) ≤ piN x + (⌊sqrt x⌋₊ - l) :=
    Nat.add_le_add_left (Nat.sub_le_sub_left hl _) _
  have hp := (Nat.nth_monotone Nat.infinite_setOfPred_prime) ha
  exact (Nat.cast_le.mpr hp).trans_lt h

theorem indexed_weak_from_115 (base : PrimeInterval.v4.optimized_strict_family)
    (hu : Buthe.v1.theorem_2_theta) (hl : Buthe.v1.theorem_2_theta_lower)
    {x : ℝ} (hx : 115 ≤ x) : Indexed 1 x := by
  rcases lt_or_ge x 153 with h | h
  · exact original_chain_sound weakCuts_checked hx h
  · exact indexed_mono_loss (by decide) ((indexed_zero (by linarith)).2 (good_from_153 base hu hl h))

theorem piN_cell {a : ℕ} {x : ℝ} (h₁ : (a : ℝ) ≤ x) (h₂ : x < (a : ℝ) + 1) :
    piN x = Nat.primeCounting a := by
  have h₀ : 0 ≤ x := (Nat.cast_nonneg a).trans h₁
  unfold piN
  rw [(Nat.floor_eq_iff h₀).2 ⟨h₁,h₂⟩]

theorem rootfloor_cell {a : ℕ} {x : ℝ} (h₁ : (a : ℝ) ≤ x) (h₂ : x < (a : ℝ) + 1) :
    ⌊sqrt x⌋₊ = Nat.sqrt a := by
  apply le_antisymm (floor_sqrt_le_of_lt_succ h₂)
  apply Nat.le_floor
  have hr : (Nat.sqrt a : ℝ) ^ 2 ≤ a := by
    rw [pow_two]
    exact_mod_cast Nat.sqrt_le a
  exact (Real.le_sqrt (Nat.cast_nonneg _) ((Nat.cast_nonneg a).trans h₁)).2 (hr.trans h₁)

theorem indexed_cell_iff {loss a q : ℕ}
    (hp : q.Prime) (hc : fastPi a + (Nat.sqrt a - loss) = fastPi (q - 1))
    {x : ℝ} (h₁ : (a : ℝ) ≤ x) (h₂ : x < (a : ℝ) + 1) :
    Indexed loss x ↔ (q : ℝ) < upper x := by
  simp only [fastPi_spec, Nat.primeCounting_sub_one] at hc
  unfold Indexed
  rw [piN_cell h₁ h₂, rootfloor_cell h₁ h₂, hc]
  have hn := Nat.nth_count hp
  change p q.primeCounting' = q at hn
  rw [hn]

set_option maxRecDepth 20000 in
theorem critical_weak {x : ℝ} (ha : 114 ≤ x) (hb : x < 115) :
    Indexed 1 x ↔ 173 < upper x := by
  apply indexed_cell_iff (a := 114) (q := 173)
  · exact (fastPrime_spec 173).1 (by decide +kernel)
  · decide +kernel
  · simpa using ha
  · norm_num
    exact hb

set_option maxRecDepth 20000 in
theorem critical_strong {x : ℝ} (ha : 152 ≤ x) (hb : x < 153) :
    Good x ↔ 227 < upper x := by
  rw [← indexed_zero (by linarith)]
  apply indexed_cell_iff (a := 152) (q := 227)
  · exact (fastPrime_spec 227).1 (by decide +kernel)
  · decide +kernel
  · simpa using ha
  · norm_num
    exact hb

theorem upper_mono : StrictMonoOn upper (Set.Ici 16) := by
  intro a ha b hb hab
  change (16 : ℝ) ≤ a at ha
  have ha0 : 0 < a := by linarith
  have hlog : log a ≤ log b := Real.log_le_log ha0 hab.le
  have hlogsixteen := Real.log_pow (2 : ℝ) 4
  norm_num at hlogsixteen
  have hla := Real.log_le_log (by norm_num : 0 < (16 : ℝ)) ha
  have hfactor : 0 ≤ c * log a - d := by
    dsimp [c,d]
    linarith [Real.log_two_gt_d9]
  have hcoef : c * log a - d ≤ c * log b - d := by
    dsimp [c]
    linarith
  have h := mul_le_mul (sqrt_le_sqrt hab.le) hcoef hfactor (sqrt_nonneg b)
  unfold upper
  linarith

theorem upper_cont : ContinuousOn upper (Set.Ici 16) := by
  unfold upper
  apply continuousOn_id.add
  apply Real.continuous_sqrt.continuousOn.mul
  exact ((continuousOn_const.mul (Real.continuousOn_log.mono (fun x hx => by
    have h : (16 : ℝ) ≤ x := hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith))).sub continuousOn_const)

theorem upper_bracket {a q : ℝ} (ha : 16 ≤ a)
    (h₁ : upper a < q) (h₂ : q < upper (a+1)) :
    ∃! r : ℝ, a < r ∧ r < a+1 ∧ upper r = q := by
  have hcon := upper_cont.mono (show Set.Icc a (a+1) ⊆ Set.Ici 16 from
    fun _ hx => ha.trans hx.1)
  have hiv := intermediate_value_Icc (show a ≤ a + 1 by linarith) hcon
    (show q ∈ Set.Icc (upper a) (upper (a+1)) from ⟨h₁.le,h₂.le⟩)
  obtain ⟨r,hr,hrq⟩ := hiv
  have hrl : a < r := lt_of_le_of_ne hr.1 (by intro he; rw [← he] at hrq; exact h₁.ne hrq)
  have hru : r < a+1 := lt_of_le_of_ne hr.2 (by intro he; rw [he] at hrq; exact h₂.ne' hrq)
  refine ⟨r,⟨hrl,hru,hrq⟩,?_⟩
  intro t ht
  exact upper_mono.injOn (ha.trans ht.1.le) (ha.trans hrl.le) (ht.2.2.trans hrq.symm)

theorem upper_le_of_bounds {a l s : ℝ} (hl : log a ≤ l) (hs : sqrt a ≤ s)
    (hf : 0 ≤ c*l-d) : upper a ≤ a+s*(c*l-d) := by
  have hl' : c * log a - d ≤ c*l-d := by dsimp [c] at *; linarith
  unfold upper
  apply add_le_add_right
  have h₁ := mul_le_mul_of_nonneg_left hl' (sqrt_nonneg a)
  have h₂ := mul_le_mul_of_nonneg_right hs hf
  exact h₁.trans h₂

theorem upper_114_lt : upper 114 < 173 := by
  have h := (RHFrontier.FinitePsiPV.LogBounds.logLower_spec 114 (by decide) (by decide)).2
  have hnum : logLower 114 = 4736198376 := by decide +kernel
  rw [hnum, Nat.cast_ofNat, Nat.cast_ofNat] at h
  have hl : log 114 ≤ 4.737 := by linarith
  have hs : sqrt 114 ≤ 10.678 := (Real.sqrt_le_iff).2 (by norm_num)
  have hu := upper_le_of_bounds hl hs (by norm_num [c,d])
  exact hu.trans_lt (by norm_num [c,d])

theorem upper_152_lt : upper 152 < 227 := by
  have h := (RHFrontier.FinitePsiPV.LogBounds.logLower_spec 152 (by decide) (by decide)).2
  have hnum : logLower 152 = 5023880442 := by decide +kernel
  rw [hnum, Nat.cast_ofNat, Nat.cast_ofNat] at h
  have hl : log 152 ≤ 5.024 := by linarith
  have hs : sqrt 152 ≤ 12.329 := (Real.sqrt_le_iff).2 (by norm_num)
  have hu := upper_le_of_bounds hl hs (by norm_num [c,d])
  exact hu.trans_lt (by norm_num [c,d])

theorem upper_115_gt : 173 < upper 115 := by
  have h := intEnd_lt_real (w := original) (a := 115) (x := 115) (by decide) (by decide) (by decide)
    (by decide +kernel) (by norm_num)
  have he : original.intEnd 115 = 173 := by decide +kernel
  rwa [he, Nat.cast_ofNat, original_real] at h

theorem upper_153_gt : 227 < upper 153 := by
  have h := intEnd_lt_real (w := original) (a := 153) (x := 153) (by decide) (by decide) (by decide)
    (by decide +kernel) (by norm_num)
  have he : original.intEnd 153 = 228 := by decide +kernel
  rw [he, Nat.cast_ofNat, original_real] at h
  linarith

theorem weak_root_exists : ∃! r : ℝ, 114 < r ∧ r < 115 ∧ upper r = 173 := by
  have h := upper_bracket (a := 114) (by norm_num) upper_114_lt (by
    convert upper_115_gt using 1; norm_num)
  norm_num at h
  exact h

theorem strong_root_exists : ∃! r : ℝ, 152 < r ∧ r < 153 ∧ upper r = 227 := by
  have h := upper_bracket (a := 152) (by norm_num) upper_152_lt (by
    convert upper_153_gt using 1; norm_num)
  norm_num at h
  exact h

theorem optimal_weak (base : PrimeInterval.v4.optimized_strict_family)
    (hu : Buthe.v1.theorem_2_theta) (hl : Buthe.v1.theorem_2_theta_lower)
    {r : ℝ} (h₁ : 114 < r) (h₂ : r < 115) (h₃ : upper r = 173) {x : ℝ} (hx : 114 ≤ x) :
    Indexed 1 x ↔ r < x := by
  rcases lt_or_ge x 115 with h | h
  · rw [critical_weak hx h, ← h₃]
    exact upper_mono.lt_iff_lt (by change (16 : ℝ) ≤ r; linarith)
      (by change (16 : ℝ) ≤ x; linarith)
  · exact ⟨fun _ => h₂.trans_le h, fun _ => indexed_weak_from_115 base hu hl h⟩

theorem optimal_strong (base : PrimeInterval.v4.optimized_strict_family)
    (hu : Buthe.v1.theorem_2_theta) (hl : Buthe.v1.theorem_2_theta_lower)
    {r : ℝ} (h₁ : 152 < r) (h₂ : r < 153) (h₃ : upper r = 227) {x : ℝ} (hx : 152 ≤ x) :
    Good x ↔ r < x := by
  rcases lt_or_ge x 153 with h | h
  · rw [critical_strong hx h, ← h₃]
    exact upper_mono.lt_iff_lt (by change (16 : ℝ) ≤ r; linarith)
      (by change (16 : ℝ) ≤ x; linarith)
  · exact ⟨fun _ => h₂.trans_le h, fun _ => good_from_153 base hu hl h⟩

theorem ordinary_budget {x : ℝ} (hx : 1 ≤ x) :
    Indexed 1 x ↔ ∀ m : ℕ, 0 < m → (m : ℝ) ≤ sqrt x →
      x < (p (piN x + (m-1)) : ℝ) ∧ (p (piN x + (m-1)) : ℝ) < upper x := by
  have hx0 : 0 ≤ x := by linarith
  constructor
  · intro h m hm hms
    have hmf : m ≤ ⌊sqrt x⌋₊ := Nat.le_floor hms
    have hp := Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.add_le_add_left
      (Nat.sub_le_sub_right hmf 1) (piN x))
    exact ⟨start_lt_nth _, (Nat.cast_le.mpr hp).trans_lt h⟩
  · intro h
    have hs : (1 : ℝ) ≤ sqrt x := (Real.le_sqrt (by norm_num) hx0).2 (by linarith)
    have hf : 1 ≤ ⌊sqrt x⌋₊ := Nat.le_floor (by simpa using hs)
    exact (h ⌊sqrt x⌋₊ (by omega) (Nat.floor_le (sqrt_nonneg _))).2

theorem ordinary_count {x : ℝ} (hx : 1 ≤ x) :
    Indexed 1 x ↔ ⌊sqrt x⌋₊ ≤ (primesBetween x (upper x)).card := by
  have hx0 : 0 ≤ x := by linarith
  have hs : (1 : ℝ) ≤ sqrt x := (Real.le_sqrt (by norm_num) hx0).2 (by linarith)
  have hf : 1 ≤ ⌊sqrt x⌋₊ := Nat.le_floor (by simpa using hs)
  unfold Indexed
  rw [nth_lt_iff hx0]
  omega

open RHFrontier.FinitePsiPV.Model (atanhLower)

def ratLogArg (k a b : ℕ) : ℝ := (2 : ℝ)^k * ((1 + (a : ℝ)/b)/(1 - (a : ℝ)/b))
def ratLogNum (k a b : ℕ) : ℕ := k * atanhLower 333333333 + atanhLower (1000000000*a/b)

theorem ratLog_spec (k a b : ℕ) (hb : 0 < b) (hab : 3*a ≤ b) :
    (ratLogNum k a b : ℝ)/1000000000 ≤ log (ratLogArg k a b) ∧
      log (ratLogArg k a b) ≤ ((ratLogNum k a b : ℝ) + 64*((k : ℝ)+1))/1000000000 := by
  have h := RHFrontier.FinitePsiPV.LogBounds.rounded_atanh_log_bounds a b hb hab
  have h2 := RHFrontier.FinitePsiPV.LogBounds.rounded_atanh_log_bounds 1 3 (by decide) (by decide)
  have h2' : (atanhLower 333333333 : ℝ) / 1000000000 ≤ log 2 ∧
      log 2 ≤ ((atanhLower 333333333 : ℝ) + 64) / 1000000000 := by
    convert h2 using 1 <;> norm_num
  have hbk : (0 : ℝ) < b := by exact_mod_cast hb
  have habR : (3 : ℝ) * a ≤ b := by exact_mod_cast hab
  have hr : (a : ℝ) / b ≤ 1 / 3 := (div_le_iff₀ hbk).2 (by linarith)
  have hnum : 0 < (1 + (a : ℝ)/b) := by positivity
  have hden : 0 < (1 - (a : ℝ)/b) := by linarith
  have hpos := div_pos hnum hden
  have hk : (0 : ℝ) ≤ k := by positivity
  have hleft := mul_le_mul_of_nonneg_left h2'.1 hk
  have hright := mul_le_mul_of_nonneg_left h2'.2 hk
  unfold ratLogArg ratLogNum
  rw [Real.log_mul (by positivity) hpos.ne', Real.log_pow]
  push_cast
  constructor <;> linarith [h.1,h.2]

theorem upper_ge_of_bounds {x l s : ℝ} (hl : l ≤ log x) (hs : s ≤ sqrt x)
    (hf : 0 ≤ c*l-d) : x+s*(c*l-d) ≤ upper x := by
  have hl' : c*l-d ≤ c*log x-d := by dsimp [c] at *; linarith
  unfold upper
  exact add_le_add_right (mul_le_mul hs hl' hf (sqrt_nonneg _)) _

theorem upper_rat_1145363 : upper (1145363/10000 : ℝ) < 173 := by
  have h := ratLog_spec 6 505363 1785363 (by decide) (by decide)
  have ha : ratLogArg 6 505363 1785363 = (1145363/10000 : ℝ) := by norm_num [ratLogArg]
  have hn : ratLogNum 6 505363 1785363 = 4740891730 := by decide +kernel
  rw [ha, hn] at h
  have hl : log (1145363/10000 : ℝ) ≤ (4740892178 / 1000000000 : ℝ) := by
    norm_num at h ⊢
    linarith [h.2]
  have hs : sqrt (1145363/10000 : ℝ) ≤ (1070216334 / 100000000 : ℝ) := (Real.sqrt_le_iff).2 (by norm_num)
  exact (upper_le_of_bounds hl hs (by norm_num [c,d])).trans_lt (by norm_num [c,d])

theorem upper_rat_1145364 : 173 < upper (1145364/10000 : ℝ) := by
  have h := ratLog_spec 6 505364 1785364 (by decide) (by decide)
  have ha : ratLogArg 6 505364 1785364 = (1145364/10000 : ℝ) := by norm_num [ratLogArg]
  have hn : ratLogNum 6 505364 1785364 = 4740892604 := by decide +kernel
  rw [ha, hn] at h
  have hl : (4740892604 / 1000000000 : ℝ) ≤ log (1145364/10000 : ℝ) := by
    norm_num at h ⊢
    linarith [h.1]
  have hs : (1070216800 / 100000000 : ℝ) ≤ sqrt (1145364/10000 : ℝ) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  exact (by norm_num [c,d] : (173 : ℝ) < _).trans_le (upper_ge_of_bounds hl hs (by norm_num [c,d]))

theorem upper_rat_1521075 : upper (1521075/10000 : ℝ) < 227 := by
  have h := ratLog_spec 7 241075 2801075 (by decide) (by decide)
  have ha : ratLogArg 7 241075 2801075 = (1521075/10000 : ℝ) := by norm_num [ratLogArg]
  have hn : ratLogNum 7 241075 2801075 = 5024587430 := by decide +kernel
  rw [ha, hn] at h
  have hl : log (1521075/10000 : ℝ) ≤ (5024587942 / 1000000000 : ℝ) := by
    norm_num at h ⊢
    linarith [h.2]
  have hs : sqrt (1521075/10000 : ℝ) ≤ (1233318694 / 100000000 : ℝ) := (Real.sqrt_le_iff).2 (by norm_num)
  exact (upper_le_of_bounds hl hs (by norm_num [c,d])).trans_lt (by norm_num [c,d])

theorem upper_rat_1521076 : 227 < upper (1521076/10000 : ℝ) := by
  have h := ratLog_spec 7 241076 2801076 (by decide) (by decide)
  have ha : ratLogArg 7 241076 2801076 = (1521076/10000 : ℝ) := by norm_num [ratLogArg]
  have hn : ratLogNum 7 241076 2801076 = 5024588086 := by decide +kernel
  rw [ha, hn] at h
  have hl : (5024588086 / 1000000000 : ℝ) ≤ log (1521076/10000 : ℝ) := by
    norm_num at h ⊢
    linarith [h.1]
  have hs : (1233319099 / 100000000 : ℝ) ≤ sqrt (1521076/10000 : ℝ) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  exact (by norm_num [c,d] : (227 : ℝ) < _).trans_le (upper_ge_of_bounds hl hs (by norm_num [c,d]))

theorem sharp_weak_root {r : ℝ} (ha : 114 < r) (hr : upper r = 173) :
    (1145363 / 10000 : ℝ) < r ∧ r < (1145364 / 10000 : ℝ) := by
  have h : r ∈ Set.Ici (16 : ℝ) := by change (16 : ℝ) ≤ r; linarith
  constructor
  · exact (upper_mono.lt_iff_lt (by norm_num) h).1 (upper_rat_1145363.trans_eq hr.symm)
  · exact (upper_mono.lt_iff_lt h (by norm_num)).1 (hr.trans_lt upper_rat_1145364)

theorem sharp_strong_root {r : ℝ} (ha : 152 < r) (hr : upper r = 227) :
    (1521075 / 10000 : ℝ) < r ∧ r < (1521076 / 10000 : ℝ) := by
  have h : r ∈ Set.Ici (16 : ℝ) := by change (16 : ℝ) ≤ r; linarith
  constructor
  · exact (upper_mono.lt_iff_lt (by norm_num) h).1 (upper_rat_1521075.trans_eq hr.symm)
  · exact (upper_mono.lt_iff_lt h (by norm_num)).1 (hr.trans_lt upper_rat_1521076)

#print axioms sharp_weak_root
#print axioms sharp_strong_root

def OrdinaryBudget (x : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → (m : ℝ) ≤ sqrt x →
    x < (p (piN x + (m-1)) : ℝ) ∧ (p (piN x + (m-1)) : ℝ) < upper x

def ExtraBudget (x : ℝ) : Prop :=
  ∀ m : ℕ, (m : ℝ) ≤ sqrt x →
    x < (p (piN x + m) : ℝ) ∧ (p (piN x + m) : ℝ) < upper x

theorem extra_budget_iff {x : ℝ} (hx : 0 ≤ x) : ExtraBudget x ↔ Good x := by
  constructor
  · intro h
    exact (good_iff hx).2 (h ⌊sqrt x⌋₊ (Nat.floor_le (sqrt_nonneg _))).2
  · intro h m hm
    apply And.intro (start_lt_nth m) ((nth_lt_iff hx m).2 ?_)
    exact_mod_cast hm.trans_lt h

theorem ordinary_onsets_exact (base : PrimeInterval.v4.optimized_strict_family)
    (hu : Buthe.v1.theorem_2_theta) (hl : Buthe.v1.theorem_2_theta_lower) :
    ∃ r : ℝ, (1145363 / 10000 : ℝ) < r ∧ r < (1145364 / 10000 : ℝ) ∧ upper r = 173 ∧
      ∀ a : ℝ, (∀ x : ℝ, a ≤ x → OrdinaryBudget x) ↔ r < a := by
  obtain ⟨r,⟨h₁,h₂,h₃⟩,_⟩ := weak_root_exists
  obtain ⟨h₄,h₅⟩ := sharp_weak_root h₁ h₃
  refine ⟨r,h₄,h₅,h₃,fun a => ⟨?_,?_⟩⟩
  · intro h
    by_contra! ha
    have hh : OrdinaryBudget r := h r ha
    have hi := (ordinary_budget (by linarith : 1 ≤ r)).2 hh
    have hs := (optimal_weak base hu hl h₁ h₂ h₃ h₁.le).1 hi
    exact (lt_irrefl _ hs)
  · intro ha x hx
    have hxr := ha.trans_le hx
    exact (ordinary_budget (by linarith : 1 ≤ x)).1
      ((optimal_weak base hu hl h₁ h₂ h₃ (by linarith)).2 hxr)

theorem extra_onsets_exact (base : PrimeInterval.v4.optimized_strict_family)
    (hu : Buthe.v1.theorem_2_theta) (hl : Buthe.v1.theorem_2_theta_lower) :
    ∃ r : ℝ, (1521075 / 10000 : ℝ) < r ∧ r < (1521076 / 10000 : ℝ) ∧ upper r = 227 ∧
      ∀ a : ℝ, (∀ x : ℝ, a ≤ x → ExtraBudget x) ↔ r < a := by
  obtain ⟨r,⟨h₁,h₂,h₃⟩,_⟩ := strong_root_exists
  obtain ⟨h₄,h₅⟩ := sharp_strong_root h₁ h₃
  refine ⟨r,h₄,h₅,h₃,fun a => ⟨?_,?_⟩⟩
  · intro h
    by_contra! ha
    have hh : ExtraBudget r := h r ha
    have hi := (extra_budget_iff (by linarith : 0 ≤ r)).1 hh
    have hs := (optimal_strong base hu hl h₁ h₂ h₃ h₁.le).1 hi
    exact (lt_irrefl _ hs)
  · intro ha x hx
    have hxr := ha.trans_le hx
    exact (extra_budget_iff (by linarith : 0 ≤ x)).2
      ((optimal_strong base hu hl h₁ h₂ h₃ (by linarith)).2 hxr)

theorem nth_of_fast {q n : ℕ} (hq : fastPrime q = true) (hn : fastPi (q-1) = n) :
    p n = q := by
  simp only [fastPi_spec, Nat.primeCounting_sub_one] at hn
  rw [← hn]
  exact Nat.nth_count ((fastPrime_spec _).1 hq)

theorem prime_rank_from_30 (base : PrimeInterval.v4.optimized_strict_family)
    (hu : Buthe.v1.theorem_2_theta) (hl : Buthe.v1.theorem_2_theta_lower)
    {n m : ℕ} (hn : 30 ≤ n) (hm0 : 0 < m) (hm : (m : ℝ) ≤ sqrt (p n)) :
    (p n : ℝ) < (p (n + m) : ℝ) ∧ (p (n + m) : ℝ) < upper (p n) := by
  have hp30 : p 30 = 127 := nth_of_fast (by decide +kernel) (by decide +kernel)
  have hp := (Nat.nth_monotone Nat.infinite_setOfPred_prime) hn
  change p 30 ≤ p n at hp
  rw [hp30] at hp
  have hx : (127 : ℝ) ≤ p n := by exact_mod_cast hp
  have hi := indexed_weak_from_115 base hu hl (show 115 ≤ (p n : ℝ) by linarith)
  have ho := (ordinary_budget (by linarith : 1 ≤ (p n : ℝ))).1 hi m hm0 hm
  rw [piN_at_prime, show n + 1 + (m - 1) = n + m by omega] at ho
  exact ho

theorem prime_rank_failure_29 :
    (10 : ℝ) ≤ sqrt (p 29) ∧ upper (p 29) < (p (29+10) : ℝ) := by
  have hp29 : p 29 = 113 := nth_of_fast (by decide +kernel) (by decide +kernel)
  have hp39 : p (29+10) = 173 := nth_of_fast (by decide +kernel) (by decide +kernel)
  rw [hp29,hp39]
  norm_num only [Nat.cast_ofNat]
  refine ⟨(Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num),?_⟩
  exact (upper_mono (a := 113) (b := 114) (by norm_num) (by norm_num) (by norm_num)).trans upper_114_lt

theorem prime_rank_extra_from_36 (base : PrimeInterval.v4.optimized_strict_family)
    (hu : Buthe.v1.theorem_2_theta) (hl : Buthe.v1.theorem_2_theta_lower)
    {n m : ℕ} (hn : 36 ≤ n) (hm : (m : ℝ) ≤ sqrt (p n)) :
    (p n : ℝ) < (p (n + 1 + m) : ℝ) ∧ (p (n + 1 + m) : ℝ) < upper (p n) := by
  have hp36 : p 36 = 157 := nth_of_fast (by decide +kernel) (by decide +kernel)
  have hp := (Nat.nth_monotone Nat.infinite_setOfPred_prime) hn
  change p 36 ≤ p n at hp
  rw [hp36] at hp
  have hx : (157 : ℝ) ≤ p n := by exact_mod_cast hp
  have hh := rank_from_153 base hu hl (show 153 ≤ (p n : ℝ) by linarith) hm
  rwa [piN_at_prime] at hh

theorem prime_rank_extra_failure_35 :
    (12 : ℝ) ≤ sqrt (p 35) ∧ upper (p 35) < (p (35+1+12) : ℝ) := by
  have hp35 : p 35 = 151 := nth_of_fast (by decide +kernel) (by decide +kernel)
  have hp48 : p (35+1+12) = 227 := nth_of_fast (by decide +kernel) (by decide +kernel)
  rw [hp35,hp48]
  norm_num only [Nat.cast_ofNat]
  refine ⟨(Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num),?_⟩
  exact (upper_mono (a := 151) (b := 152) (by norm_num) (by norm_num) (by norm_num)).trans upper_152_lt

/-- The checker rejects a missing stop, a duplicated/backward cut, and the
cell beginning at the last bad integer for each convention. -/
theorem checker_regression :
    chain original 0 153 1423 [] = false ∧ chain original 0 153 1423 [153,1423] = false ∧
    chain original 0 152 153 [153] = false ∧ chain original 1 114 115 [115] = false := by decide +kernel

theorem requested_at_1000 (base : PrimeInterval.v4.optimized_strict_family)
    (hu : Buthe.v1.theorem_2_theta) (hl : Buthe.v1.theorem_2_theta_lower)
    {x : ℝ} (hx : 1000 ≤ x) : OrdinaryBudget x ∧ ExtraBudget x := by
  have h1 := indexed_weak_from_115 base hu hl (show 115 ≤ x by linarith)
  have h2 := good_from_153 base hu hl (show 153 ≤ x by linarith)
  exact ⟨(ordinary_budget (by linarith)).1 h1, (extra_budget_iff (by linarith)).2 h2⟩

theorem piN_eq_cms_piReal (x : ℝ) : IEANTN.CMSFunctional.piReal x = piN x := rfl

theorem piReal_eq (x : ℝ) : IEANTN.primeCounting x = (piN x : ℝ) := rfl

#print axioms requested_at_1000
#print axioms octic_budget_index
#print axioms budgetUpper_le
#print axioms ordinary_onsets_exact
#print axioms extra_onsets_exact
#print axioms prime_rank_from_30
#print axioms prime_rank_failure_29
#print axioms prime_rank_extra_from_36
#print axioms prime_rank_extra_failure_35
#print axioms checker_regression
#print axioms narrowCuts_checked
#print axioms efficientCuts_checked
#print axioms narrow_from_1000
#print axioms efficient_from_100

#print axioms weakCuts_checked
#print axioms critical_weak
#print axioms critical_strong
#print axioms weak_root_exists
#print axioms strong_root_exists
#print axioms optimal_weak
#print axioms optimal_strong
#print axioms ordinary_budget
#print axioms ordinary_count
#print axioms count_open
#print axioms fastPrime_spec
#print axioms fastPi_spec
#print axioms chain_sound
#print axioms strongCuts_checked
#print axioms small_from_153
#print axioms buthe_efficient_to_cap
#print axioms buthe_narrow_to_cap
#print axioms buthe_bridge
#print axioms good_from_153
#print axioms rank_from_153
#print axioms at_prime_from_153

end
end RankBlock
