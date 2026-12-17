import Mathlib.Tactic

namespace Stability
open List

/-- Combine arbitrary local gains and losses and a size factor. -/
theorem compress (g l : List ℝ)
    (hg : ∀ x ∈ g, 0 ≤ x) (hl : ∀ x ∈ l, x ∈ Set.Icc (0:ℝ) 1)
    {u v w y : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (hw : 0 < w)
    (gs : u ≤ g.sum) (ls : l.sum ≤ 1-v) (sz : w < y) :
    w * (1+u) * v <
      y * (g.map (fun x => 1+x)).prod * (l.map (fun x => 1-x)).prod := by
  have G : 1+g.sum ≤ (g.map (fun x => 1+x)).prod := by
    clear gs
    induction g with
    | nil => simp
    | cons a t ih =>
      have ha := hg a (by simp)
      have ht : ∀ x ∈ t, 0 ≤ x := fun x hx => hg x (by simp [hx])
      have hs := List.sum_nonneg ht
      simp only [sum_cons, map_cons, prod_cons]
      nlinarith [ih ht, mul_le_mul_of_nonneg_left (ih ht) ha]
  have L : 1-l.sum ≤ (l.map (fun x => 1-x)).prod := by
    clear ls
    induction l with
    | nil => simp
    | cons a t ih =>
      have ha := hl a (by simp)
      have ht : ∀ x ∈ t, x ∈ Set.Icc (0:ℝ) 1 := fun x hx => hl x (by simp [hx])
      have hs := List.sum_nonneg (fun x hx => (ht x hx).1)
      simp only [sum_cons, map_cons, prod_cons]
      nlinarith [mul_le_mul_of_nonneg_left (ih ht) (sub_nonneg.mpr ha.2), ha.1]
  have G' : 1+u ≤ (g.map (fun x => 1+x)).prod := by linarith
  have L' : v ≤ (l.map (fun x => 1-x)).prod := by linarith
  calc
    _ < y * (1+u) * v := by gcongr
    _ ≤ _ := by
      have hy := hw.trans sz
      have hp : 0 ≤ (g.map (fun x => 1+x)).prod := by linarith
      gcongr

theorem sigma_margin {z : ℝ} (hz : 0 < z) (hb : z ≤ 1/9968) :
    1+15*z < (1-z)*(1+66*z)*(1-49*z) := by
  nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hb), pow_pos hz 3]

theorem family_margin {z : ℝ} (hz : 0 < z) (hb : z ≤ 1/9968) :
    1+z/2 < (1-2*z)*(1+55*z)*(1-52*z) := by
  nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hb), pow_pos hz 3]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem constants :
    let b : ℚ := 101/100
    b^19 < 2 ∧ b^1275 < 400000 ∧
    66 < (38 / b^12 + 42 / b^24) / (1011/1000) ∧
    45*b^7 < 49 ∧
    55 < (38 / b^24 + 42 / b^48) / (1011/1000) ∧
    45*b^14 < 52 := by
  have h : (101/100:ℚ)^1275 < 400000 := by
    rw [show 1275 = 85*15 by rfl, pow_mul]
    norm_num
  simp only [h, true_and]
  norm_num

#print axioms compress
#print axioms sigma_margin
#print axioms family_margin
#print axioms constants
end Stability
