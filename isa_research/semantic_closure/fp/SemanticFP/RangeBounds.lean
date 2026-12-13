import SemanticFP.Domain

namespace SemanticFP
open Arm
set_option exponentiation.threshold 2048

/-- At the top binade, rounding the halfway point raises the exponent
because the lower neighbour's significand 2^53-1 is odd. -/
private theorem carry {u : ℚ} (lo : 0 ≤ u) (hi : u < (2:ℚ)^53) :
    roundMantissa u = 2^53 ↔ (2:ℚ)^53 - 1/2 ≤ u := by
  let n := ⌊u⌋₊
  have nl : (n:ℚ) ≤ u := Nat.floor_le lo
  have nh : u < (n:ℚ)+1 := Nat.lt_floor_add_one _
  have nn : n < 2^53 := (Nat.floor_lt lo).2 (by exact_mod_cast hi)
  rw [mantissa_formula]
  change (if u-n>1/2 ∨ (u-n=1/2 ∧ n%2=1) then n+1 else n) = 2^53 ↔ _
  by_cases top : n=2^53-1
  · rw [top]
    norm_num
    constructor <;> intro h
    · by_contra! bad
      have := h bad.le
      linarith
    · intro b; linarith
  · have small : n ≤ 2^53-2 := by omega
    have cs : (n:ℚ) ≤ (2:ℚ)^53-2 := by norm_num at small ⊢; exact_mod_cast small
    split_ifs <;> constructor <;> intro h <;> first | omega | linarith

/-- Exact magnitude interval for this deliberately normal-before-round fragment.
The upper limit is exactly halfway between the largest finite number and 2^1024. -/
def normalMagnitude (m : ℚ) : Prop :=
  m=0 ∨ pow2 (-1022) ≤ m ∧ m < ((2:ℚ)^53-1/2)*pow2 971

theorem magnitude_characterization (m : ℚ) (hm : 0 ≤ m) : InRange m ↔ normalMagnitude m := by
  by_cases z : m=0
  · simp [InRange,normalMagnitude,z]
  have hpos : 0 < m := lt_of_le_of_ne hm (Ne.symm z)
  have low : -1022 ≤ exponent m ↔ pow2 (-1022) ≤ m :=
    (Int.zpow_le_iff_le_log (b:=2) (by decide) hpos).symm
  have top := Int.lt_zpow_succ_log_self (b:=2) (by decide) m
  change m < pow2 (exponent m+1) at top
  have bot := Int.zpow_log_le_self (b:=2) (by decide) hpos
  change pow2 (exponent m) ≤ m at bot
  simp only [InRange,normalMagnitude,z,false_or,low]
  by_cases middle : exponent m < 1023
  · have up : exponent m+1 ≤ 1023 := by omega
    have b : pow2 (exponent m+1) ≤ pow2 1023 :=
      zpow_le_zpow_right₀ (by decide : (1:ℚ) ≤ 2) up
    have lim : pow2 1023 < ((2:ℚ)^53-1/2)*pow2 971 := by norm_num [pow2]
    have hi := (top.trans_le b).trans lim
    simp only [middle,le_of_lt middle,hi,true_or,true_and]
  by_cases big : 1023 < exponent m
  · have up : (1024:ℤ) ≤ exponent m := by omega
    have b : pow2 1024 ≤ pow2 (exponent m) :=
      zpow_le_zpow_right₀ (by decide : (1:ℚ) ≤ 2) up
    have lim : ((2:ℚ)^53-1/2)*pow2 971 < pow2 1024 := by norm_num [pow2]
    have hi := not_lt_of_ge ((lim.le.trans b).trans bot)
    simp only [not_le.mpr big,hi,false_and,and_false]
  have atTop : exponent m = 1023 := by omega
  rw [atTop] at top ⊢
  let u : ℚ := m/pow2 1023*2^52
  have mm : u = m / pow2 971 := by dsimp [u]; norm_num [pow2]; ring
  have upos : 0 ≤ u := by dsimp [u,pow2]; positivity
  have uhi : u < (2:ℚ)^53 := by
    rw [mm,div_lt_iff₀ (by unfold pow2; positivity)]
    norm_num [pow2] at top ⊢
    exact top
  have eq := carry upos uhi
  change _ ∧ (1023:ℤ) ≤ 1023 ∧ ((1023:ℤ)<1023 ∨ roundMantissa u ≠ 2^53) ↔ _
  simp only [le_refl,lt_self_iff_false,false_or,true_and]
  rw [ne_eq,eq,not_le,mm,div_lt_iff₀ (by unfold pow2; positivity)]

theorem unpack_magnitude_nonneg {w : UInt64} {a : Value} (h : unpack64 w = some a) :
    0 ≤ a.magnitude := by
  simp only [unpack64] at h
  split_ifs at h <;> simp_all only [Option.some.injEq]
  · cases h; rfl
  · cases h; unfold pow2; positivity

/-- This version of the operand closure contains no log, floor, rounded word,
or admission decision: the endpoints are constants of the binary64 format. -/
theorem exact_range_of_admissible {op : Operator} {x y : UInt64} (h : admissible op x y) :
    ∃ a b, unpack64 x = some a ∧ unpack64 y = some b ∧
      match op with
      | .mul => normalMagnitude (a.magnitude*b.magnitude)
      | .div => b.magnitude ≠ 0 ∧ normalMagnitude (a.magnitude/b.magnitude)
      | .add => normalMagnitude |a.real + signed b.sign b.magnitude|
      | .sub => normalMagnitude |a.real + signed (!b.sign) b.magnitude| := by
  obtain ⟨a,b,ax,by_,ok⟩ := h
  refine ⟨a,b,ax,by_,?_⟩
  have nn := unpack_magnitude_nonneg ax
  have nm := unpack_magnitude_nonneg by_
  cases op with
  | add | sub => exact (magnitude_characterization _ (abs_nonneg _)).1 ok
  | mul => exact (magnitude_characterization _ (mul_nonneg nn nm)).1 ok
  | div => exact ⟨ok.1,(magnitude_characterization _ (div_nonneg nn nm)).1 ok.2⟩

end SemanticFP
