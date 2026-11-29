/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import FrontierPrimitivePack
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
noncomputable section
open Real Set
namespace CubeOccupancy

def Has (k : ℕ) (x y : ℝ) : Prop :=
  ∃ s : Finset ℕ, s.card = k ∧ ∀ p ∈ s, Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) < y

theorem Has.mono {k : ℕ} {x y u v : ℝ} (h : Has k x y) (hu : u ≤ x) (hv : y ≤ v) :
    Has k u v := by
  obtain ⟨s, hs, hp⟩ := h
  exact ⟨s, hs, fun p hps => ⟨(hp p hps).1, hu.trans_lt (hp p hps).2.1,
    (hp p hps).2.2.trans_le hv⟩⟩

theorem has_four {x y : ℝ} (p q r s : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) (hs : Nat.Prime s) (hx : x < (p : ℝ))
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hy : (s : ℝ) < y) : Has 4 x y := by
  have hpf : (p : ℝ) < q := by exact_mod_cast hpq
  have hqf : (q : ℝ) < r := by exact_mod_cast hqr
  have hrf : (r : ℝ) < s := by exact_mod_cast hrs
  refine ⟨{p,q,r,s}, ?_, ?_⟩
  · simp [ne_of_lt hpq, ne_of_lt hqr, ne_of_lt hrs, ne_of_lt (hpq.trans hqr),
      ne_of_lt (hqr.trans hrs), ne_of_lt (hpq.trans (hqr.trans hrs))]
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨hp,hx,hpf.trans (hqf.trans (hrf.trans hy))⟩
    · exact ⟨hq,hx.trans hpf,hqf.trans (hrf.trans hy)⟩
    · exact ⟨hr,hx.trans (hpf.trans hqf),hrf.trans hy⟩
    · exact ⟨hs,hx.trans (hpf.trans (hqf.trans hrf)),hy⟩

/-- Trial division with a structurally recursive Bool loop. Bound 181 covers
    every witness in the finite bridge. -/
def noDiv (n : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => !(n % (i+2) == 0) && noDiv n i

theorem noDiv_sound (n i : ℕ) (h : noDiv n i = true) :
    ∀ d : ℕ, 2 ≤ d → d ≤ i+1 → ¬ d ∣ n := by
  induction i with
  | zero => intro d hd hd'; omega
  | succ i ih =>
    simp only [noDiv, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro d hd hd'
    by_cases he : d = i+2
    · subst d
      intro hv
      have hm := Nat.mod_eq_zero_of_dvd hv
      simp [hm] at h
    · exact ih h.2 d hd (by omega)

def isSmallPrime (n : ℕ) : Bool := n.ble 32768 && 2 ≤ n && noDiv n 180

theorem isSmallPrime_sound {n : ℕ} (h : isSmallPrime n = true) : Nat.Prime n := by
  simp only [isSmallPrime, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at h
  have hs : Nat.sqrt n ≤ 181 := by
    have ht : Nat.sqrt n < 182 := Nat.sqrt_lt.mpr (by have := h.1.1; omega)
    omega
  exact Nat.prime_def_le_sqrt.mpr ⟨h.1.2, fun d hd hd' =>
    noDiv_sound n 180 h.2 d hd (hd'.trans hs)⟩

def rowCheck (a b g p : ℕ) (rest : List ℕ) : Bool :=
  match rest with
  | q :: r :: s :: _ =>
    decide (a < p ∧ p < q ∧ q < r ∧ r < s ∧
      271 * (s-a) ≤ 42*g) && isSmallPrime p && isSmallPrime q && isSmallPrime r && isSmallPrime s
  | _ => decide (271*(b-a) ≤ 42*g)

def cert (a b g : ℕ) (xs : List ℕ) : Bool :=
  match xs with
  | [] => decide (271*(b-a) ≤ 42*g)
  | p :: rest =>
    rowCheck a b g p rest && (if 3 ≤ rest.length then cert p b g rest else true)
termination_by structural xs

def closedCover (a b g : ℕ) : Prop := ∀ x y : ℝ, (a : ℝ) ≤ x → y ≤ (b : ℝ) →
  (42 : ℝ)/271 * g < y-x → Has 4 x y

theorem cert_sound (b g : ℕ) (xs : List ℕ) (a : ℕ) (h : cert a b g xs = true) :
    closedCover a b g := by
  intro x y hx hy hw
  have last (hh : 271*(b-a) ≤ 42*g) : Has 4 x y := by
    have hw' : (271 : ℝ)*(y-x) > 42*(g : ℝ) := by linarith
    by_cases hab : a ≤ b
    · have hh' : (271 : ℝ)*((b : ℝ)-a) ≤ 42*(g : ℝ) := by exact_mod_cast hh
      linarith
    · have h' : (b : ℝ) < a := by exact_mod_cast (Nat.lt_of_not_ge hab)
      have hg : (0 : ℝ) ≤ g := by positivity
      linarith
  match xs with
  | [] => exact last (by simpa [cert, rowCheck] using h)
  | [_] => exact last (by simpa [cert, rowCheck] using h)
  | [_,_] => exact last (by simpa [cert, rowCheck] using h)
  | [_,_,_] => exact last (by simpa [cert, rowCheck] using h)
  | p :: q :: r :: s :: tail =>
    rw [cert] at h
    simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq, List.length_cons,
      show ∀ z : ℕ, 3 ≤ z+1+1+1 by omega, ↓reduceIte] at h
    obtain ⟨⟨⟨⟨⟨⟨hap,hpq,hqr,hrs,hgap⟩,hp⟩,hq⟩,hr⟩,hs⟩, htail⟩ := h
    by_cases hxp : x < (p : ℝ)
    · have has : a ≤ s := (hap.trans (hpq.trans (hqr.trans hrs))).le
      have hgap' : (271 : ℝ)*((s : ℝ)-a) ≤ 42*(g : ℝ) := by exact_mod_cast hgap
      exact has_four p q r s (isSmallPrime_sound hp) (isSmallPrime_sound hq)
        (isSmallPrime_sound hr) (isSmallPrime_sound hs) hxp hpq hqr hrs (by linarith)
    · exact cert_sound b g (q :: r :: s :: tail) p htail x y (le_of_not_gt hxp) hy hw
termination_by xs.length

def aCube (n : ℕ) : ℝ := (n : ℝ)^3
def bCube (n : ℕ) : ℝ := ((n : ℝ)+1)^3
def gap (n : ℕ) : ℝ := bCube n - aCube n
def Threshold (n : ℕ) : Prop := ∀ x y : ℝ, aCube n ≤ x → y ≤ bCube n →
    (42 : ℝ)/271 * gap n < y-x → Has 4 x y

theorem cert_cube {n : ℕ} (xs : List ℕ)
    (h : cert (n^3) ((n+1)^3) ((n+1)^3-n^3) xs = true) : Threshold n := by
  have hb : n^3 ≤ (n+1)^3 := by
    exact Nat.pow_le_pow_left (by omega) _
  simpa only [closedCover,aCube,bCube,gap,Nat.cast_sub hb,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    Threshold] using cert_sound ((n+1)^3) ((n+1)^3-n^3) xs (n^3) h

end CubeOccupancy

namespace CubeOccupancy

open IEANTN.CMSFunctional

/-- BR v2, explicit interval proof (finite part): the source lower-prime domain
    is [11, 4·10^18], and the next prime is not clipped at the top. -/
def HistoricalGap : Prop :=
  ∀ i : ℕ, (11 : ℝ) ≤ (primeAt i : ℝ) → (primeAt i : ℝ) ≤ 4*10^18 →
    (primeAt (i+1) : ℝ) - (primeAt i : ℝ) < log (primeAt i : ℝ)^2

theorem next_from_historical (hist : HistoricalGap) (x B : ℝ)
    (hx : 11 ≤ x) (hxB : x ≤ B) (hB : B ≤ 4*10^18) :
    ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) < x+log B^2 := by
  have hx0 : 0 ≤ x := by linarith
  let a := ⌊x⌋₊ + 1
  let m := Nat.count Nat.Prime a
  let q := Nat.nth Nat.Prime m
  have hqa : a ≤ q :=
    (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp le_rfl
  have hxq : x < (q : ℝ) := by
    have ha : x < (a : ℝ) := by simpa [a] using Nat.lt_floor_add_one x
    exact ha.trans_le (by exact_mod_cast hqa)
  have hm : 0 < m := by
    by_contra hh
    have hm0 : m = 0 := by omega
    simp [q, hm0, Nat.nth_prime_zero_eq_two] at hxq
    linarith
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hiq : q = primeAt (i+1) := by simp [q, hi, primeAt]
  have hia : Nat.nth Nat.Prime i < a := by
    apply Nat.nth_lt_of_lt_count
    change i < m
    omega
  have hix : (primeAt i : ℝ) ≤ x := by
    have hif : primeAt i ≤ ⌊x⌋₊ := by
      change Nat.nth Nat.Prime i ≤ ⌊x⌋₊
      omega
    exact (by exact_mod_cast hif : (primeAt i : ℝ) ≤ (⌊x⌋₊ : ℕ)).trans (Nat.floor_le hx0)
  have hi11 : (11 : ℝ) ≤ (primeAt i : ℝ) := by
    have hz : 11 < Nat.nth Nat.Prime (i+1) := by
      have hz' : (11 : ℝ) < (primeAt (i+1) : ℝ) := hx.trans_lt (hiq ▸ hxq)
      exact_mod_cast hz'
    have hle := Nat.le_nth_of_lt_nth_succ hz (by decide : Nat.Prime 11)
    exact_mod_cast hle
  have hgap := hist i hi11 (hix.trans (hxB.trans hB))
  have hlog := log_le_log (by linarith : 0 < (primeAt i : ℝ)) (hix.trans hxB)
  have hlog0 := log_nonneg (show (1 : ℝ) ≤ primeAt i by linarith)
  have hsq := pow_le_pow_left₀ hlog0 hlog 2
  exact ⟨q, Nat.prime_nth_prime m, hxq, by rw [hiq]; linarith⟩

theorem count_from_historical (hist : HistoricalGap) (k : ℕ) (x y B : ℝ)
    (hx : 11 ≤ x) (hy : y ≤ B) (hB : B ≤ 4*10^18)
    (hw : (k : ℝ)*log B^2 ≤ y-x) : Has k x y := by
  induction k generalizing x with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ k ih =>
    have hW0 : (0 : ℝ) ≤ log B^2 := sq_nonneg _
    have hxy : x ≤ y := by
      linarith [le_trans (by positivity : (0 : ℝ) ≤ ((k+1 : ℕ) : ℝ)*log B^2) hw]
    obtain ⟨p,hp,hxp,hpW⟩ := next_from_historical hist x B hx (hxy.trans hy) hB
    push_cast at hw
    have hk : (0 : ℝ) ≤ (k : ℝ)*log B^2 := by positivity
    have hpy : (p : ℝ) < y := by linarith
    obtain ⟨s,hs,hps⟩ := ih (p:ℝ) (hx.trans hxp.le) (by linarith)
    have hpnot : p ∉ s := fun hh => lt_irrefl _ (hps p hh).2.1
    refine ⟨insert p s, by simp [hpnot,hs], ?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨hp,hxp,hpy⟩
    · exact ⟨(hps a ha).1,hxp.trans (hps a ha).2.1,(hps a ha).2.2⟩

theorem gap_poly (n : ℕ) : gap n = 3*(n : ℝ)^2+3*(n : ℝ)+1 := by
  unfold gap aCube bCube
  ring

theorem historical_geometry {n : ℕ} (hn : 32 ≤ n) :
    4 * log (bCube n)^2 < (42 : ℝ)/271 * gap n := by
  have hn' : (32 : ℝ) ≤ n := by exact_mod_cast hn
  let z : ℝ := (n : ℝ)+1
  have hz : 33 ≤ z := by dsimp [z]; linarith
  have hz0 : 0 < z := by linarith
  have h32 : log (33 : ℝ) ≤ 7/2 := by
    have hratio := log_le_sub_one_of_pos (by norm_num : 0 < (33 : ℝ)/32)
    have hlog : log (33 : ℝ) = 5*log 2+log (33/32) := by
      have hp := log_pow (2 : ℝ) 5
      norm_num at hp
      rw [← hp]
      rw [← log_mul (by norm_num : (32 : ℝ) ≠ 0) (by norm_num : (33/32 : ℝ) ≠ 0)]
      norm_num
    linarith [log_two_lt_d9]
  have hr := log_le_sub_one_of_pos (by positivity : 0 < z/33)
  rw [log_div hz0.ne' (by norm_num)] at hr
  have hL : log z ≤ (7 : ℝ)/64*n := by dsimp [z] at *; linarith
  have hL0 := log_nonneg (show 1 ≤ z by linarith)
  have hsq := pow_le_pow_left₀ hL0 hL 2
  have hn2 : 0 < (n : ℝ)^2 := by positivity
  have he : bCube n = z^3 := rfl
  rw [he, log_pow, gap_poly]
  push_cast
  nlinarith

theorem hist_cube {n : ℕ} (hist : HistoricalGap) (hn : 32 ≤ n)
    (hB : bCube n ≤ 4*10^18) :
    ∀ x y : ℝ, aCube n ≤ x → y ≤ bCube n →
      (42 : ℝ)/271 * gap n ≤ y-x → Has 4 x y := by
  intro x y hx hy hw
  have hn' : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : (11 : ℝ) ≤ aCube n := by
    exact (by norm_num : (11 : ℝ) ≤ 32^3).trans (pow_le_pow_left₀ (by norm_num) hn' 3)
  exact count_from_historical hist 4 x y (bCube n) (ha.trans hx) hy hB
    (by push_cast; exact ((historical_geometry hn).trans_le hw).le)

end CubeOccupancy
