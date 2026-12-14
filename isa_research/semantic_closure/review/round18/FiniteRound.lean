import FiniteGrid

namespace RawAdd
open SemanticFP SemanticFP.Arm SemanticFP.UnpackSource ExactTiny
set_option exponentiation.threshold 2048

/-- Source FADD cancellation sign and the three disjoint FPRoundBase regions. -/
def rounded (r : ℚ) (fpsr : Nat) : Option (UInt64 × Nat) := do
  if r=0 then return (SpecialSource.encode .zero (OperandBody.cancelSign .add),fpsr)
  let neg := decide (r<0)
  let m := |r|
  if m<pow2 (-1022) then ExactTiny.round neg m fpsr
  else if overflowMidpoint ≤ m then AddOverflow.round neg m fpsr
  else
    let (w,ix) ← RoundSource.fromDefault neg m
    return (w,RegisterSource.inexactFPSR fpsr ix)

theorem tiny_word {x y} (a : Finite x) (b : Finite y) (lo : 0 < |sum x y|) (hi : |sum x y|<pow2 (-1022)) (fpsr : Nat) :
    rounded (sum x y) fpsr=some (bits (decide (sum x y<0)) (frac x y),fpsr) := by
  obtain ⟨p,q⟩ := tiny a b lo hi
  simpa only [rounded,abs_pos.mp lo,ite_false,hi,ite_true] using round_exact (decide (sum x y<0)) |sum x y| _ fpsr p q (grid a b)

theorem tiny_value {x y} (a : Finite x) (b : Finite y) (lo : 0 < |sum x y|) (hi : |sum x y|<pow2 (-1022)) :
    let w := bits (decide (sum x y<0)) (frac x y)
    (unpack w false).cls=.nonzero ∧ (unpack w false).value=sum x y := by
  obtain ⟨p,q⟩ := tiny a b lo hi
  obtain ⟨ex,fr,sg⟩ := bits_fields (decide (sum x y<0)) _ q
  have scale : subMagnitude (frac x y)=(frac x y:ℚ)*unit := by unfold subMagnitude; rw [←normal_cutoff]; ring
  dsimp only
  rw [cases64]
  simp only [ex,fr,sg,p.ne',Bool.false_eq_true,or_self,ite_true,ite_false,scale,←grid a b,signed]
  by_cases neg : sum x y<0
  · simp [neg,abs_of_neg neg]
  · simp [neg,abs_of_nonneg (le_of_not_gt neg)]

theorem normal_round {r : ℚ} (lower : pow2 (-1022) ≤ |r|) (upper : |r|<overflowMidpoint) (fpsr : Nat) :
    ∃ (w : UInt64) (ix : Bool), RoundSource.fromDefault (decide (r<0)) |r|=some (w,ix) ∧
      rounded r fpsr=some (w,if ix then fpsr ||| 16 else fpsr) := by
  have positive : 0 < |r| := (zpow_pos (by norm_num : (0:ℚ)<2) (-1022:ℤ)).trans_le lower
  have admiss := (magnitude_characterization |r| (abs_nonneg _)).2 (Or.inr ⟨lower,upper⟩)
  obtain ⟨⟨w,ix⟩,old⟩ := (range_iff_return (decide (r<0)) _).1 admiss
  have src := (RoundSource.round_agrees (decide (r<0)) _ (abs_nonneg _)).trans old
  exact ⟨w,ix,src,by simp [rounded,abs_pos.mp positive,not_lt_of_ge lower,not_le_of_gt upper,src,RegisterSource.inexact_eq,updateFPSR]⟩

theorem overflow_round {r : ℚ} (large : overflowMidpoint≤|r|) (fpsr : Nat) :
    rounded r fpsr=some (AddOverflow.infinity (decide (r<0)),(fpsr ||| 4) ||| 16) := by
  have lower : pow2 (-1022)≤|r| := (show pow2 (-1022)≤overflowMidpoint by norm_num [pow2,overflowMidpoint]).trans large
  have pos := AddOverflow.threshold_pos.trans_le large
  simp [rounded,abs_pos.mp pos,not_lt_of_ge lower,large,AddOverflow.round_large _ _ _ large]

theorem zero_round (fpsr : Nat) : rounded 0 fpsr=some (0,fpsr) := by
  simp [rounded,OperandBody.cancel_eq,SpecialSource.zero_eq,zeroBits]

theorem finite_total {x y} (a : Finite x) (b : Finite y) (fpsr : Nat) :
    ∃ w mask, (mask=0 ∨ mask=16 ∨ mask=20) ∧ rounded (sum x y) fpsr=some (w,fpsr ||| mask) := by
  by_cases z : sum x y=0
  · exact ⟨0,0,Or.inl rfl,by simp [z,zero_round]⟩
  by_cases sub : |sum x y|<pow2 (-1022)
  · exact ⟨_,0,Or.inl rfl,by simpa using tiny_word a b (abs_pos.mpr z) sub fpsr⟩
  by_cases large : overflowMidpoint≤|sum x y|
  · exact ⟨_,20,Or.inr (Or.inr rfl),by simpa [Nat.or_assoc] using overflow_round large fpsr⟩
  obtain ⟨w,ix,_,done⟩ := normal_round (le_of_not_gt sub) (lt_of_not_ge large) fpsr
  cases ix
  · exact ⟨w,0,Or.inl rfl,by simpa using done⟩
  · exact ⟨w,16,Or.inr (Or.inl rfl),done⟩

end RawAdd
