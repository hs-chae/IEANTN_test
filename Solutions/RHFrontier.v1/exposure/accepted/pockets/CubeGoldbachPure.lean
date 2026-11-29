/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import GoldbachPureHelpers

set_option autoImplicit false
noncomputable section
open Real BigOperators
namespace RHFrontier.CubeGoldbach
open IEANTN.CubePrimePockets

/-- Pairs are ordered as left-pocket × right-pocket. No reversed pair is added.
This lower bound concerns represented even sums, not every even in the interval. -/
theorem prime_pocket_sumset {a b Lw Rw q : ℝ} (ha : 2 ≤ a) (hq : 0 < q)
    (hgeometry : a < a + Lw ∧ a + Lw < b - Rw ∧ b - Rw < b)
    (hL : q * sqrt a < ((openPrimes a (a + Lw)).card : ℝ))
    (hR : q * sqrt a < ((openPrimes (b - Rw) b).card : ℝ)) :
    let L := openPrimes a (a + Lw)
    let R := openPrimes (b - Rw) b
    let S := edgeSums L R
    (∀ s ∈ S, Even s ∧ a + b - Rw < (s : ℝ) ∧ (s : ℝ) < a + b + Lw) ∧
      2 * q * sqrt a - 1 < (S.card : ℝ) ∧
      q ^ 2 * a < ((∑ s ∈ S, edgeReps L R s : ℕ) : ℝ) ∧
      ∃ s ∈ S, q ^ 2 * a / (1 + (Lw + Rw) / 2) < (edgeReps L R s : ℝ) := by
  dsimp only
  set L := openPrimes a (a + Lw)
  set R := openPrimes (b - Rw) b
  set S := edgeSums L R
  obtain ⟨h1, hsep, h2⟩ := hgeometry
  have hpl : ∀ p ∈ L, p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) < a + Lw :=
    fun _ hp => (mem_openPrimes (by linarith : 0 ≤ a + Lw)).mp hp
  have hpr : ∀ p ∈ R, p.Prime ∧ b - Rw < (p : ℝ) ∧ (p : ℝ) < b :=
    fun _ hp => (mem_openPrimes (by linarith : 0 ≤ b)).mp hp
  have hS : ∀ s ∈ S, Even s ∧ a + b - Rw < (s : ℝ) ∧ (s : ℝ) < a + b + Lw := by
    intro s hs
    obtain ⟨⟨p, r⟩, hpr', rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hp, hr⟩ := Finset.mem_product.mp hpr'
    obtain ⟨hpP, hpa, hpA⟩ := hpl p hp
    obtain ⟨hrP, hrb, hrB⟩ := hpr r hr
    have hpo : Odd p := hpP.odd_of_ne_two (by intro hh; subst p; norm_num at hpa; linarith)
    have hro : Odd r := hrP.odd_of_ne_two (by intro hh; subst r; norm_num at hrb; linarith)
    refine ⟨hpo.add_odd hro, ?_, ?_⟩ <;> simp [pairSum] <;> linarith
  have sqpos : 0 < q * sqrt a := mul_pos hq (Real.sqrt_pos.2 (by linarith))
  have hLp : L.Nonempty := Finset.card_pos.mp (by exact_mod_cast (sqpos.trans hL))
  have hRp : R.Nonempty := Finset.card_pos.mp (by exact_mod_cast (sqpos.trans hR))
  have hSp : S.Nonempty := (hLp.product hRp).image _
  have hlarge : 2 * q * sqrt a - 1 < (S.card : ℝ) := by
    have hcard : (L.card : ℝ) + (R.card : ℝ) ≤ (S.card : ℝ) + 1 := by
      exact_mod_cast sumset_size hLp hRp
    linarith
  have hTot : q ^ 2 * a < (L.card : ℝ) * (R.card : ℝ) := by
    have hh := mul_lt_mul'' hL hR sqpos.le sqpos.le
    have hs : (q * sqrt a) * (q * sqrt a) = q ^ 2 * a := by
      calc
        _ = q ^ 2 * (sqrt a) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt (by linarith)]
    rw [hs] at hh
    exact hh
  have hTot' : q ^ 2 * a < ((∑ s ∈ S, edgeReps L R s : ℕ) : ℝ) := by
    rw [total_reps]
    exact_mod_cast hTot
  refine ⟨hS, hlarge, hTot', ?_⟩
  let k := 1 + (Lw + Rw) / 2
  have hk : (S.card : ℝ) < k := by
    have hh := even_span hSp hS
    dsimp [k]
    linarith
  have hk0 : 0 < k := lt_of_le_of_lt (by positivity : 0 ≤ (S.card : ℝ)) hk
  have hA : 0 < q ^ 2 * a / k := by positivity
  by_contra! hno
  have hsums : (∑ s ∈ S, (edgeReps L R s : ℝ)) ≤
      (S.card : ℝ) * (q ^ 2 * a / k) := by
    calc
      _ ≤ ∑ _s ∈ S, q ^ 2 * a / k := Finset.sum_le_sum hno
      _ = _ := by simp
  push_cast at hTot'
  have hlim := mul_lt_mul_of_pos_right hk hA
  have hid : k * (q ^ 2 * a / k) = q ^ 2 * a := by field_simp
  linarith

end RHFrontier.CubeGoldbach
