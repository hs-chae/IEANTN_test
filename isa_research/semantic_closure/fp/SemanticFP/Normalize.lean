import SemanticFP.Reference
import Mathlib.Tactic
import FreshFP.Rounding

namespace SemanticFP
open Arm

private theorem pow2_pos (e : ℤ) : 0 < pow2 e := by unfold pow2; positivity
private theorem pow2_add (a b : ℤ) : pow2 (a+b) = pow2 a * pow2 b :=
  zpow_add₀ (by decide) a b
private theorem pow2_sub (a b : ℤ) : pow2 (a-b) = pow2 a / pow2 b :=
  zpow_sub₀ (by decide) a b

/-- Transparent view of the frozen numerator/denominator shift; the connection to
the actual private implementation is by definitional equality at the round call. -/
def parts (n d : ℕ) (k : ℤ) : ℕ × ℕ :=
  if k ≥ 0 then (n <<< k.toNat,d) else (n,d <<< (-k).toNat)

theorem parts_value (n d : ℕ) (k : ℤ) :
    ((parts n d k).1 : ℚ) / (parts n d k).2 = (n : ℚ)/d * pow2 k := by
  cases k with
  | ofNat i =>
    simp [parts,pow2,Nat.shiftLeft_eq,div_mul_eq_mul_div]
  | negSucc i =>
    simp [parts,pow2,Nat.shiftLeft_eq, zpow_negSucc,div_eq_mul_inv,
      mul_assoc,mul_comm]

theorem parts_pos (n d : ℕ) (k : ℤ) (hd : 0 < d) : 0 < (parts n d k).2 := by
  unfold parts
  split <;> simp [Nat.shiftLeft_eq,hd,pow_pos]

def candidate (n d : ℕ) := (n.log2 : ℤ) - d.log2

def leading (n d : ℕ) (e : ℤ) : ℤ :=
  let k := candidate n d
  let p := parts n d (-k)
  e+k-(if p.1 < p.2 then 1 else 0)

/-- Uniqueness of the postcondition of the two normalization loops. -/
theorem exponent_of_binade {m : ℚ} {e : ℤ} (lo : pow2 e ≤ m) (hi : m < pow2 (e+1)) :
    exponent m = e := by
  have hm := lt_of_lt_of_le (pow2_pos e) lo
  have a := (Int.zpow_le_iff_le_log (R:=ℚ) (b:=2) (x:=e) (by decide) hm).mp lo
  have b := (Int.lt_zpow_iff_log_lt (R:=ℚ) (b:=2) (x:=e+1) (by decide) hm).mp hi
  unfold exponent
  omega

private theorem log_interval {n : ℕ} (h : n ≠ 0) :
    pow2 (n.log2 : ℤ) ≤ (n : ℚ) ∧ (n : ℚ) < 2 * pow2 (n.log2 : ℤ) := by
  simp only [pow2,zpow_natCast]
  constructor
  · exact_mod_cast Nat.log2_self_le h
  · have z := Nat.lt_log2_self (n:=n)
    rw [pow_succ, Nat.mul_comm] at z
    exact_mod_cast z

theorem normalized_leading (n d : ℕ) (e : ℤ) (hn : n ≠ 0) (hd : d ≠ 0) :
    exponent ((n : ℚ)/d * pow2 e) = leading n d e := by
  let k := candidate n d
  let p := parts n d (-k)
  let u : ℚ := (n : ℚ)/d * pow2 (-k)
  have dpos : (0:ℚ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have pn := log_interval hn
  have pd := log_interval hd
  have kn := pow2_pos (n.log2 : ℤ)
  have kd := pow2_pos (d.log2 : ℤ)
  have ke : pow2 (-k) = pow2 (d.log2 : ℤ) / pow2 (n.log2 : ℤ) := by
    dsimp [k,candidate]; rw [neg_sub,pow2_sub]
  have uh : 1/2 < u ∧ u < 2 := by
    dsimp [u]; rw [ke]
    constructor
    · rw [div_mul_div_comm, lt_div_iff₀ (mul_pos dpos kn)]
      nlinarith [mul_lt_mul_of_pos_right pd.2 kn,
        mul_le_mul_of_nonneg_right pn.1 kd.le]
    · rw [div_mul_div_comm, div_lt_iff₀ (mul_pos dpos kn)]
      nlinarith [mul_lt_mul_of_pos_right pn.2 kd,
        mul_le_mul_of_nonneg_right pd.1 kn.le]
  have ppos : (0:ℚ) < p.2 := by exact_mod_cast parts_pos n d (-k) (Nat.pos_of_ne_zero hd)
  have cmp : p.1 < p.2 ↔ u < 1 := by
    change _ ↔ (n:ℚ)/d*pow2 (-k) < 1
    rw [← parts_value,div_lt_one ppos]
    exact Nat.cast_lt.symm
  have m : (n:ℚ)/d*pow2 e = u*pow2 (e+k) := by
    dsimp [u]; rw [pow2_add]; simp [pow2, zpow_neg]; field_simp
  rw [m]
  change exponent _ = e+k-(if p.1 < p.2 then 1 else 0)
  split
  · rename_i h
    have tmp : pow2 (e+k-1) = pow2 (e+k)/2 := by rw [pow2_sub]; rfl
    apply exponent_of_binade
    · rw [tmp]; nlinarith [mul_lt_mul_of_pos_right uh.1 (pow2_pos (e+k))]
    · rw [sub_add_cancel]; nlinarith [mul_lt_mul_of_pos_right (cmp.mp h) (pow2_pos (e+k))]
  · rename_i h
    simp only [sub_zero]
    apply exponent_of_binade
    · have := le_of_not_gt (mt cmp.mpr h)
      nlinarith [mul_le_mul_of_nonneg_right this (pow2_pos (e+k)).le]
    · rw [pow2_add (e+k) 1]; change _ < pow2 (e+k)*2
      nlinarith [mul_lt_mul_of_pos_right uh.2 (pow2_pos (e+k))]

end SemanticFP
