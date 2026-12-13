import SemanticFP.Loops
import SemanticFP.Round
import Mathlib.Basic.Real.Basic

namespace SemanticFP.Arm

noncomputable def realMantissa (x : ℝ) : ℕ :=
  let m := ⌊x⌋₊
  let error := x-m
  if error > 1/2 ∨ (error = 1/2 ∧ m%2=1) then m+1 else m

/-- Real-valued post-normalization clauses, with the actual Arm bit slices,
FPCR=0 and finite-normal-intermediate domain. -/
noncomputable def roundReal (neg : Bool) (value : ℝ) : Option (UInt64 × Bool) :=
  if value=0 then some (zeroBits neg,false)
  else
    let e := Int.log 2 value
    if e < -1022 ∨ 1023 < e then none
    else
      let u := value/(2:ℝ)^e * 2^52
      let sig := realMantissa u
      let carry := sig = 2^53
      let f := e+1023+(if carry then 1 else 0)
      if f ≥ 2047 then none else
        let bits := (if neg then 2^63 else 0)+f.toNat*2^52+
          (if carry then sig/2 else sig) % 2^52
        some (bits.toUInt64,decide (u ≠ (⌊u⌋₊ : ℕ)))

private theorem log_cast (x : ℚ) (h : 0 < x) : Int.log 2 (x:ℝ) = exponent x := by
  have lo := Int.zpow_log_le_self (b:=2) (by decide) h
  have hi := Int.lt_zpow_succ_log_self (b:=2) (by decide) x
  have hR : 0 < (x:ℝ) := by exact_mod_cast h
  have loR : (2:ℝ)^exponent x ≤ (x:ℝ) := by simpa [exponent] using (Rat.cast_le (K:=ℝ)).2 lo
  have hiR : (x:ℝ) < (2:ℝ)^(exponent x+1) := by simpa [exponent] using (Rat.cast_lt (K:=ℝ)).2 hi
  have l := (Int.zpow_le_iff_le_log (b:=2) (by decide) hR).mp loR
  have u := (Int.lt_zpow_iff_log_lt (b:=2) (by decide) hR).mp hiR
  omega

private theorem floor_cast (x : ℚ) : ⌊(x : ℝ)⌋₊ = ⌊x⌋₊ := by
  rw [← Int.floor_toNat,← Int.floor_toNat,Rat.floor_cast]

theorem mantissa_cast (x : ℚ) : realMantissa (x:ℝ) = roundMantissa x := by
  rw [mantissa_formula]
  unfold realMantissa
  simp only [floor_cast]
  let err := x-(⌊x⌋₊ : ℚ)
  have eqe : (x:ℝ) - (⌊x⌋₊ : ℕ) = (err : ℝ) := by simp [err]
  rw [eqe]
  have gt : (err:ℝ) > 1/2 ↔ err > 1/2 := by simpa using (Rat.cast_lt (K:=ℝ) (p:=(1/2:ℚ)) (q:=err))
  have eq : (err:ℝ) = 1/2 ↔ err=1/2 := by simpa using (Rat.cast_inj (α:=ℝ) (p:=err) (q:=(1/2:ℚ)))
  simp only [gt,eq]
  rfl

theorem round_cast (neg : Bool) (x : ℚ) (hx : 0 ≤ x) : roundReal neg (x:ℝ) = round64 neg x := by
  by_cases zero : x=0
  · simp [zero,roundReal,round64]
  have pos : 0 < x := lt_of_le_of_ne hx (Ne.symm zero)
  let u := x/pow2 (exponent x)*2^52
  have cast_u : (x:ℝ)/(2:ℝ)^exponent x*2^52 = (u:ℝ) := by simp [u,pow2]
  have flag : (u:ℝ) ≠ (⌊u⌋₊ : ℕ) ↔ u ≠ (⌊u⌋₊ : ℕ) := by norm_cast
  simp only [roundReal,round64,Rat.cast_eq_zero,zero,ite_false,log_cast x pos,cast_u,
    floor_cast,mantissa_cast,flag]
  rfl

end SemanticFP.Arm

namespace SemanticFP

theorem round_eq_real (neg : Bool) (n d : ℕ) (e : ℤ) (hd : d ≠ 0) :
    FreshFP.Float64.round neg n d e = Arm.roundReal neg (((n:ℚ)/d*Arm.pow2 e:ℚ):ℝ) := by
  rw [Arm.round_cast _ _ (by unfold Arm.pow2; positivity)]
  exact round_eq_reference _ _ _ _ hd

end SemanticFP
