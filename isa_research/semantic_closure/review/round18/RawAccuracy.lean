import RawCompatible
import OverflowTie

namespace RawAdd
open SemanticFP SemanticFP.Arm SemanticFP.UnpackSource ExactTiny

theorem finite_nonzero {x y} (a : Finite x) (b : Finite y) (nz : sum x y≠0) (fpsr : Nat) :
    lane x y fpsr=rounded (sum x y) fpsr := by
  rw [lane,finite_form a b]
  apply if_neg
  rintro ⟨sx,sy,_⟩
  exact nz (by rw [sum,zero_value sx,zero_value sy,add_zero])

def negativeZero (x y : UInt64) :=
  decide ((unpack x false).cls=.zero ∧ (unpack y false).cls=.zero ∧
    (unpack x false).sign=true ∧ (unpack y false).sign=true)

theorem cancellation {x y} (a : Finite x) (b : Finite y) (zero : sum x y=0) (fpsr : Nat) :
    lane x y fpsr=some (zeroBits (negativeZero x y),fpsr) := by
  rw [lane,finite_form a b,zero,zero_round]
  unfold negativeZero
  by_cases zx : (unpack x false).cls=.zero <;> by_cases zy : (unpack y false).cls=.zero <;>
    cases sx : (unpack x false).sign <;> cases sy : (unpack y false).sign <;> simp [zx,zy,sx,sy,zeroBits]

theorem correct_finite {x y} (a : Finite x) (b : Finite y) (below : |sum x y|<overflowMidpoint) (fpsr : Nat) :
    ∃ (w : UInt64) (ix : Bool), lane x y fpsr=some (w,if ix then fpsr ||| 16 else fpsr) ∧ Finite w ∧
      ∀ z, Finite z → |sum x y-(unpack w false).value|≤|sum x y-(unpack z false).value| := by
  by_cases zero : sum x y=0
  · refine ⟨_,false,cancellation a b zero fpsr,?_,?_⟩
    · left; rw [cases64]; cases negativeZero x y <;> rfl
    · intro z _
      have out : (unpack (zeroBits (negativeZero x y)) false).value=0 := by rw [cases64]; cases negativeZero x y <;> rfl
      simp [zero,out]
  rw [finite_nonzero a b zero]
  have pos := abs_pos.mpr zero
  by_cases low : |sum x y|<pow2 (-1022)
  · obtain ⟨cls,val⟩ := tiny_value a b pos low
    exact ⟨_,false,tiny_word a b pos low fpsr,Or.inr cls,fun z _ => by simp [val]⟩
  · obtain ⟨w,ix,src,done⟩ := normal_round (le_of_not_gt low) below fpsr
    have uw := rounded_word_value _ _ pos w ix src
    refine ⟨w,ix,done,(accepted_value uw).1,?_⟩
    intro z fin
    have nearest := returned_word_is_nearest _ _ pos w ix src z fin
    by_cases neg : sum x y<0
    · simpa [neg,signed,abs_of_neg neg] using nearest
    · simpa [neg,signed,abs_of_nonneg (le_of_not_gt neg)] using nearest

theorem correct_overflow {x y} (a : Finite x) (b : Finite y) (large : overflowMidpoint≤|sum x y|) (fpsr : Nat) :
    lane x y fpsr=some (AddOverflow.infinity (decide (sum x y<0)),(fpsr ||| 4) ||| 16) :=
  (finite_nonzero a b (abs_pos.mp (AddOverflow.threshold_pos.trans_le large)) fpsr).trans (overflow_round large fpsr)

theorem tiny_sticky {x y} (a : Finite x) (b : Finite y) (small : |sum x y|<pow2 (-1022)) (fpsr : Nat) :
    ∃ w, lane x y fpsr=some (w,fpsr) ∧ (unpack w false).value=sum x y := by
  by_cases zero : sum x y=0
  · refine ⟨_,cancellation a b zero fpsr,?_⟩
    rw [zero,cases64]; cases negativeZero x y <;> rfl
  · refine ⟨_,(finite_nonzero a b zero fpsr).trans (tiny_word a b (abs_pos.mpr zero) small fpsr),?_⟩
    exact (tiny_value a b (abs_pos.mpr zero) small).2

theorem ties_even {x y w t} (a : Finite x) (b : Finite y) (fpsr : Nat)
    (actual : lane x y fpsr=some (w,t)) (pos : 0 < |sum x y|)
    (half : let u := AddOverflow.gridIndex |sum x y|; u-(⌊u⌋₊:ℕ)=1/2) : w.toNat%2=0 := by
  by_cases large : overflowMidpoint≤|sum x y|
  · have eq := congrArg Prod.fst (Option.some.inj (actual.symm.trans (correct_overflow a b large fpsr)))
    change w=AddOverflow.infinity _ at eq
    rw [eq]; cases decide (sum x y<0) <;> decide
  by_cases low : |sum x y|<pow2 (-1022)
  · have idx : AddOverflow.gridIndex |sum x y|=(frac x y:ℚ) := by
      rw [AddOverflow.gridIndex,if_pos low,grid a b]; field_simp [unit_pos.ne']
    simp [idx] at half
  obtain ⟨v,ix,src,done⟩ := normal_round (le_of_not_gt low) (lt_of_not_ge large) fpsr
  rw [finite_nonzero a b (abs_pos.mp pos) fpsr] at actual
  have eq := congrArg Prod.fst (Option.some.inj (actual.symm.trans done))
  change w=v at eq; rw [eq]
  apply returned_word_tie_even _ _ pos _ _ src
  simpa [AddOverflow.gridIndex,low,AddOverflow.scaled] using half

end RawAdd
