import SemanticFP.Normalize

namespace SemanticFP
open Arm FreshFP.Float64

theorem mantissa_and_flag (a b : ℕ) (hb : 0 < b) :
    roundMantissa ((a : ℚ)/b) = nearest a b ∧
    (decide ((a:ℚ)/b ≠ (⌊(a:ℚ)/b⌋₊ : ℕ)) = (a%b != 0)) := by
  have bpos : (0:ℚ) < b := by exact_mod_cast hb
  have decomp : (a:ℚ)/b - (a/b : ℕ) = (a%b : ℕ)/ (b:ℚ) := by
    apply (eq_div_iff (ne_of_gt bpos)).mpr
    have h : ((a%b : ℕ):ℚ) + b*(a/b : ℕ) = a := by exact_mod_cast Nat.mod_add_div a b
    field_simp
    linarith
  have gt : (a%b : ℕ)/(b:ℚ) > 1/2 ↔ 2*(a%b) > b := by
    change (1/2 : ℚ) < ((a%b : ℕ):ℚ) / (b:ℚ) ↔ _
    rw [lt_div_iff₀ bpos]; constructor <;> intro h
    · exact_mod_cast (show (2:ℚ)* (a%b : ℕ) > b by linarith)
    · have hi : (2:ℚ)*(a%b : ℕ) > b := by exact_mod_cast h
      linarith
  have eq : (a%b : ℕ)/(b:ℚ) = 1/2 ↔ 2*(a%b) = b := by
    rw [div_eq_iff (ne_of_gt bpos)]; constructor <;> intro h
    · exact_mod_cast (show (2:ℚ)* (a%b : ℕ) = b by linarith)
    · have hi : (2:ℚ)*(a%b : ℕ) = b := by exact_mod_cast h
      linarith
  have exact_iff : ((a:ℚ)/b = (a/b : ℕ)) ↔ a%b = 0 := by
    rw [← sub_eq_zero,decomp,div_eq_zero_iff]
    simp [ne_of_gt bpos]
  constructor
  · simp only [mantissa_formula,Rat.natFloor_natCast_div_natCast,decomp,gt,eq,nearest]
    split <;> simp_all
  · by_cases hz : a%b=0 <;> simp [Rat.natFloor_natCast_div_natCast,exact_iff,hz]

private def roundBody (neg : Bool) (n d : ℕ) (e : ℤ) : Option (UInt64 × Bool) :=
  let sign : ℕ := if neg then 2^63 else 0
  if d = 0 then none
  else if n = 0 then some (sign.toUInt64,false)
  else
    let lead := leading n d e
    if lead < -1022 ∨ 1023 < lead then none
    else
      let (a,b) := parts n d (e-lead+52)
      let m := nearest a b
      let c := m == 2^53
      let field := lead+1023+(if c then 1 else 0)
      if field ≥ 2047 then none
      else some ((sign+field.toNat*2^52+((if c then m/2 else m)-2^52)).toUInt64,
        a%b != 0)

private theorem roundBody_eq (neg : Bool) (n d : ℕ) (e : ℤ) :
    FreshFP.Float64.round neg n d e = roundBody neg n d e := by
  simp [FreshFP.Float64.round,roundBody, leading,candidate,nearest]
  rfl

theorem round_eq_reference (neg : Bool) (n d : ℕ) (e : ℤ) (hd : d ≠ 0) :
    FreshFP.Float64.round neg n d e = round64 neg ((n:ℚ)/d*pow2 e) := by
  rw [roundBody_eq]
  by_cases hn : n = 0
  · subst n; cases neg <;> simp [roundBody,round64,hd,zeroBits]
  have dp : (0:ℚ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have np : (0:ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have pos (i : ℤ) : 0 < pow2 i := by unfold pow2; positivity
  let m : ℚ := (n:ℚ)/d*pow2 e
  have mp : 0 < m := mul_pos (div_pos np dp) (pos e)
  let l := leading n d e
  have hl : exponent m = l := normalized_leading n d e hn hd
  let p := parts n d (e-l+52)
  let u := m/pow2 l*2^52
  have val : (p.1:ℚ)/p.2 = u := by
    dsimp [p,u,m]; rw [parts_value]
    unfold pow2
    rw [zpow_add₀ (by decide),zpow_sub₀ (by decide)]
    norm_num; ring
  have mant := mantissa_and_flag p.1 p.2 (parts_pos _ _ _ (Nat.pos_of_ne_zero hd))
  rw [val] at mant
  have bounds : (2:ℚ)^52 ≤ u ∧ u < (2:ℚ)^53 := by
    have lo := Int.zpow_log_le_self (b:=2) (by decide) mp
    have hi := Int.lt_zpow_succ_log_self (b:=2) (by decide) m
    change pow2 (exponent m) ≤ m at lo
    change m < pow2 (exponent m + 1) at hi
    rw [hl] at lo hi
    unfold pow2 at hi
    rw [zpow_add₀ (by decide),zpow_one] at hi
    have b1 : 1 ≤ m/pow2 l := (one_le_div (pos l)).2 lo
    have b2 : m/pow2 l < 2 := (div_lt_iff₀ (pos l)).2 (by simpa [pow2,mul_comm] using hi)
    dsimp [u]; constructor <;> linarith
  have fmin : 2^52 ≤ ⌊u⌋₊ := (Nat.le_floor_iff (by linarith [bounds.1] : 0 ≤ u)).2 (by exact_mod_cast bounds.1)
  have fmax : ⌊u⌋₊ < 2^53 := (Nat.floor_lt (by linarith [bounds.1] : 0 ≤ u)).2 (by exact_mod_cast bounds.2)
  have mm : 2^52 ≤ nearest p.1 p.2 ∧ nearest p.1 p.2 ≤ 2^53 := by
    rw [←mant.1]; simp only [mantissa_formula]; split <;> omega
  have frac : (if nearest p.1 p.2 == 2^53 then nearest p.1 p.2 / 2 else nearest p.1 p.2) - 2^52 =
      (if nearest p.1 p.2 = 2^53 then nearest p.1 p.2 / 2 else nearest p.1 p.2) % 2^52 := by
    split <;> simp_all <;> omega
  simp only [roundBody,hd,hn,ite_false,round64,show ((n:ℚ)/d*pow2 e) = m from rfl,ne_of_gt mp,
    hl,← show leading n d e = l from rfl]
  change (if l < -1022 ∨ 1023 < l then _ else _) = (if l < -1022 ∨ 1023 < l then _ else _)
  split
  · rfl
  · change (if _ then none else some _) = (if _ then none else some _)
    rw [mant.1,mant.2,frac]
    simp only [beq_iff_eq]
    rfl

end SemanticFP
