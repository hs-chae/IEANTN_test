import OverflowExamples
import OverflowObserve

namespace AddOverflow
open SemanticFP SemanticFP.Arm SemanticFP.UnpackSource ExactTiny

/-- Count mantissa units at the actual binary64 precision for the exact
    result. The subnormal part of the format has one fixed quantum. -/
def gridIndex (m : ℚ) : ℚ := if m<pow2 (-1022) then m/unit else scaled m

theorem tie_even {x y w t} (a : Normal x) (b : Normal y) (fpsr : Nat)
    (r : AddOverflow.lane x y fpsr=some (w,t))
    (positive : 0 < |sum x y|)
    (half : let u := gridIndex |sum x y|; u-(⌊u⌋₊:ℕ)=1/2) :
    w.toNat%2=0 := by
  by_cases overflow : overflowMidpoint ≤ |sum x y|
  · have h := congrArg Prod.fst (Option.some.inj (r.symm.trans (large_word ⟨a,b,overflow⟩ fpsr)))
    change w=infinity _ at h
    rw [h]; cases decide (sum x y<0) <;> decide
  by_cases tiny : |sum x y|<pow2 (-1022)
  · have o : signField x≠signField y := by
      by_contra! same
      have lowerA := (magnitude_bounds x a).1
      have lowerB := (magnitude_bounds y b).1
      have p : 0<pow2 (-1022) := zpow_pos (by norm_num) _
      have aa := (accepted_value (normal_operand x a)).2
      have bb := (accepted_value (normal_operand y b)).2
      rw [sum,←aa,←bb] at tiny
      change |signed (signField x) (value x).magnitude+signed (signField y) (value y).magnitude|<_ at tiny
      rw [same] at tiny
      cases sy : signField y <;> simp [sy,signed,abs_lt] at tiny <;> linarith
    have grid := (on_lattice x y ⟨a,b,o,positive,tiny⟩).2.2
    have index : gridIndex |sum x y|=(fraction x y:ℚ) := by
      rw [gridIndex,if_pos tiny,grid]; field_simp [unit_pos.ne']
    simp [index] at half
  · have adm : admissible .add x y := (old_iff_range a b).2 (Or.inr ⟨le_of_not_gt tiny,lt_of_not_ge overflow⟩)
    obtain ⟨⟨v,ix⟩,ev⟩ := (admitted_iff_return _ _ _).1 adm
    rw [binary_source_agrees] at ev
    have old : ExactTiny.lane x y fpsr=some (v,RegisterSource.inexactFPSR fpsr ix) := by
      rw [old_lane x y fpsr adm]
      simp [oldLane,ev]
    have id := congrArg Prod.fst (Option.some.inj (r.symm.trans (preserves old)))
    change w=v at id; rw [id]
    have expr : exactBinary .add (value x) (value y)=sum x y := by
      simp only [exactBinary,sum, (accepted_value (normal_operand x a)).2,(accepted_value (normal_operand y b)).2]
    have orig := tie_even_word .add x y (value x) (value y) v ix (normal_operand x a) (normal_operand y b) ev
    rw [expr] at orig
    apply orig positive
    simpa [gridIndex,tiny,scaled] using half

end AddOverflow
