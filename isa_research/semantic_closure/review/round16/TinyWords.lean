import TinyAdd

namespace ExactTiny
open SemanticFP SemanticFP.Arm SemanticFP.UnpackSource
set_option exponentiation.threshold 2048
set_option maxRecDepth 65536

private theorem low_bits (s : Bool) (j : Nat) (h : j<2^63) :
    (bits s j).toNat=(if s then 2^63 else 0)+j := by
  apply UInt64.toNat_ofNat_of_lt'
  cases s <;> change _<2^64 <;> simp <;> omega

theorem bits_fields (s : Bool) (q : Nat) (h : q<2^52) :
    expField (bits s q)=0 ∧ fracField (bits s q)=q ∧ signField (bits s q)=s := by
  have r := low_bits s q (by omega)
  unfold expField fracField signField
  rw [r]
  cases s <;> simp <;> omega

private theorem scaleFrac (q : Nat) : subMagnitude q=(q:ℚ)*unit := by
  unfold subMagnitude
  rw [←normal_cutoff]; ring

theorem returned_value (x y : UInt64) (h : Domain x y) :
    let w := bits (decide (sum x y<0)) (fraction x y)
    (unpack w false).cls=.nonzero ∧ (unpack w false).value=sum x y ∧
      (unpack w false).inputDenorm=false := by
  obtain ⟨p,u,mag⟩ := on_lattice x y h
  obtain ⟨e,f,s⟩ := bits_fields (decide (sum x y<0)) (fraction x y) u
  dsimp only
  rw [cases64]
  simp only [e,f,s,p.ne',Bool.false_eq_true,or_self,ite_true,ite_false,scaleFrac,←mag,signed]
  by_cases neg : sum x y<0
  · simp [neg,abs_of_neg neg]
  · simp [neg,abs_of_nonneg (le_of_not_gt neg)]

private def normalWord (s : Bool) (q : Nat) := bits s (2^52+q)

private theorem small_normal (s : Bool) (q : Nat) (h : q<2^52) :
    Normal (normalWord s q) ∧ signField (normalWord s q)=s ∧
    units (normalWord s q)=(if s then -((2:ℤ)^52+q) else (2:ℤ)^52+q) := by
  have val := low_bits s (2^52+q) (by omega)
  change (normalWord s q).toNat=_ at val
  have ep : expField (normalWord s q)=1 := by
    unfold expField; rw [val]; cases s <;> simp <;> omega
  have fr : fracField (normalWord s q)=q := by
    unfold fracField; rw [val]; cases s <;> simp <;> omega
  have sg : signField (normalWord s q)=s := by
    unfold signField; rw [val]; cases s <;> simp <;> omega
  simp [Normal,units,magnitudeUnits,ep,fr,sg]

/-- All 2*(2^52−1) signed nonzero subnormal words occur as exact differences
    of two normal operands. Both signs include the least and greatest subnormal. -/
theorem every_subnormal (s : Bool) (q fpsr : Nat) (hp : 0<q) (hq : q<2^52) :
    ∃ x y, Domain x y ∧ add 0 x y fpsr=some (bits s q,fpsr) := by
  let x := normalWord s q
  let y := normalWord (!s) 0
  obtain ⟨nx,sx,ux⟩ := small_normal s q hq
  obtain ⟨ny,sy,uy⟩ := small_normal (!s) 0 (by decide)
  have sig : signField x ≠ signField y := by change signField (normalWord _ _) ≠ _; rw [sx,sy]; cases s <;> decide
  have num : units x+units y=(if s then -(q:ℤ) else (q:ℤ)) := by
    change units (normalWord _ _)+units (normalWord _ _)=_
    rw [ux,uy]; cases s <;> simp <;> omega
  have pos : 0<(q:ℚ)*unit := mul_pos (by exact_mod_cast hp) unit_pos
  have top : (q:ℚ)*unit<pow2 (-1022) := by rw [←normal_cutoff]; exact mul_lt_mul_of_pos_right (by exact_mod_cast hq) unit_pos
  have sumEq := sum_units x y nx ny
  rw [num] at sumEq
  have mag : |sum x y|=(q:ℚ)*unit := by
    rw [sumEq]
    cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true,Int.cast_natCast,Int.cast_neg,neg_mul,abs_neg,abs_of_pos pos]
  have sgn : decide (sum x y<0)=s := by
    rw [sumEq]
    cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true,Int.cast_natCast,Int.cast_neg,neg_mul,
      neg_lt_zero,pos,pos.not_gt,decide_true,decide_false]
  have dom : Domain x y := ⟨nx,ny,sig,mag ▸ pos,mag ▸ top⟩
  have frac : fraction x y=q := by unfold fraction; rw [num]; cases s <;> simp
  exact ⟨x,y,dom,by simpa [sgn,frac] using accepted x y fpsr dom⟩

end ExactTiny
