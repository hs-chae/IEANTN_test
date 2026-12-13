import SemanticFP.RoundCorrespondence

namespace SemanticFP
open Arm NormalizeSource

/-- Independent nearest-even criterion for the source integer significand. The
quantifier includes every natural grid point, on both sides of a halfway case. -/
theorem nearest_even_grid (u : ℚ) (hu : 0≤u) :
    (∀ k : Nat, |u-(roundMantissa u:ℚ)| ≤ |u-(k:ℚ)|) ∧
    (u-(⌊u⌋₊:ℕ)=1/2 → roundMantissa u % 2=0) := by
  let n := ⌊u⌋₊
  have lo : (n:ℚ) ≤ u := Nat.floor_le hu
  have hi : u < (n:ℚ)+1 := Nat.lt_floor_add_one _
  rw [mantissa_formula]
  change (∀ k : Nat, |u-((if u-(n:ℚ)>1/2 ∨ (u-(n:ℚ)=1/2 ∧ n%2=1) then n+1 else n : Nat):ℚ)| ≤
    |u-(k:ℚ)|) ∧ (u-(n:ℚ)=1/2 → (if u-(n:ℚ)>1/2 ∨ (u-(n:ℚ)=1/2 ∧ n%2=1) then n+1 else n)%2=0)
  split_ifs with h
  · have half : 1/2 ≤ u-(n:ℚ) := by rcases h with a|a; exact a.le; exact a.1.ge
    constructor
    · intro k
      rw [Nat.cast_add,Nat.cast_one,abs_of_nonpos (by linarith : u-((n:ℚ)+1)≤0)]
      by_cases ksmall : k≤n
      · have kq : (k:ℚ)≤n := by exact_mod_cast ksmall
        rw [abs_of_nonneg (by linarith : 0≤u-(k:ℚ))]; linarith
      · have kq : (n:ℚ)+1≤k := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge ksmall)
        rw [abs_of_nonpos (by linarith : u-(k:ℚ)≤0)]; linarith
    · intro equal
      rcases h with hh|hh
      · linarith
      · omega
  · have half : u-(n:ℚ) ≤ 1/2 := le_of_not_gt fun hh => h (Or.inl hh)
    constructor
    · intro k
      rw [abs_of_nonneg (by linarith : 0≤u-(n:ℚ))]
      by_cases ksmall : k≤n
      · have kq : (k:ℚ)≤n := by exact_mod_cast ksmall
        rw [abs_of_nonneg (by linarith : 0≤u-(k:ℚ))]; linarith
      · have kq : (n:ℚ)+1≤k := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge ksmall)
        rw [abs_of_nonpos (by linarith : u-(k:ℚ)≤0)]; linarith
    · intro equal
      have : n%2≠1 := fun odd => h (Or.inr ⟨equal,odd⟩)
      omega

end SemanticFP

namespace SemanticFP
open Arm NormalizeSource

def cell (e : ℤ) (k : Nat) : ℚ := (k:ℚ)*(pow2 e / 2^52)

private theorem cell_first (e : ℤ) : cell e (2^52) = pow2 e := by
  unfold cell; push_cast; ring

private theorem cell_end (e : ℤ) : cell e (2^53) = pow2 (e+1) := by
  unfold cell pow2
  rw [zpow_add_one₀ (by decide)]
  push_cast; ring

private theorem cell_mono (e : ℤ) {k j : Nat} (h : k≤j) : cell e k ≤ cell e j :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) (div_nonneg (zpow_nonneg (by norm_num) _) (by norm_num))

private theorem bin_mono {a b : ℤ} (h : a≤b) : pow2 a ≤ pow2 b :=
  zpow_le_zpow_right₀ (by norm_num) h

/-- The selected grid point is closest even when compared with normalized
binary64 significands in *any* other binade, across both neighboring boundaries. -/
theorem nearest_all_normal_binades {m mant : ℚ} {e : ℤ} (run : Runs m mant e)
    (g : ℤ) (k : Nat) (lo : 2^52≤k) (hi : k<2^53) :
    |m-cell e (roundMantissa (mant*2^52))| ≤ |m-cell g k| := by
  obtain ⟨_,hm⟩ := normalization_spec run
  obtain ⟨a,b,up,down⟩ := run
  rw [program_eq] at up down
  obtain ⟨mlo,mhi⟩ := ((second_iff ..).1 down).interval ((first_iff ..).1 up).end_ge
  have ep : 0 < pow2 e := zpow_pos (by norm_num) _
  have scale : 0 < pow2 e / 2^52 := div_pos ep (by norm_num)
  have exactValue : m = (mant*2^52)*(pow2 e / 2^52) := by
    rw [hm]; field_simp
  let q := roundMantissa (mant*2^52)
  have same (j : Nat) : |m-cell e q| ≤ |m-cell e j| := by
    have hu : 0 ≤ mant * 2^52 := by linarith
    have v := (nearest_even_grid (mant*2^52) hu).1 j
    rw [exactValue]
    unfold cell
    rw [←sub_mul,←sub_mul,abs_mul,abs_mul,abs_of_pos scale]
    exact mul_le_mul_of_nonneg_right v scale.le
  have low : pow2 e ≤ m := by
    have u := mul_le_mul_of_nonneg_right mlo ep.le
    have t := (eq_div_iff ep.ne').1 hm
    linarith
  have upper : m < pow2 (e+1) := by
    have u := mul_lt_mul_of_pos_right mhi ep
    have t := (eq_div_iff ep.ne').1 hm
    rw [show pow2 (e+1)=pow2 e*2 by exact zpow_add_one₀ (by decide) e]
    linarith
  rcases lt_trichotomy g e with below|rfl|above
  · have small := (cell_mono g (Nat.le_of_lt hi)).trans (cell_end g ▸ bin_mono (show g+1≤e by omega))
    have bnd := same (2^52)
    rw [cell_first,abs_of_nonneg (sub_nonneg.mpr low)] at bnd
    rw [abs_of_nonneg (sub_nonneg.mpr (small.trans low))]
    linarith
  · exact same k
  · have large : pow2 (e+1) ≤ cell g k := (bin_mono (show e+1≤g by omega)).trans (cell_first g ▸ cell_mono g lo)
    have bnd := same (2^53)
    rw [cell_end,abs_of_nonpos (sub_nonpos.mpr upper.le)] at bnd
    rw [abs_of_nonpos (sub_nonpos.mpr (upper.le.trans large))]
    linarith

end SemanticFP
