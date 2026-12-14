import SemanticFP.OperandAccuracy
import SemanticFP.OperatorSource

namespace ExactTiny
open SemanticFP SemanticFP.Arm SemanticFP.UnpackSource
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

def Normal (w : UInt64) : Prop := 0<expField w ∧ expField w<2047
instance (w : UInt64) : Decidable (Normal w) := inferInstanceAs (Decidable (_ ∧ _))

def unit : ℚ := pow2 (-1074)
def magnitudeUnits (w : UInt64) := (2^52+fracField w)*2^(expField w-1)
def units (w : UInt64) : ℤ :=
  if signField w then -(magnitudeUnits w : ℤ) else (magnitudeUnits w : ℤ)
def sum (x y : UInt64) := (unpack x false).value+(unpack y false).value

theorem unit_pos : 0<unit := zpow_pos (by norm_num) _
theorem normal_cutoff : (2:ℚ)^52*unit=pow2 (-1022) := by norm_num [unit,pow2]

theorem normal_value (w : UInt64) (h : Normal w) :
    (unpack w false).value = (units w : ℚ)*unit := by
  have he : expField w≠0 := Nat.ne_of_gt h.1
  have hf : expField w≠2047 := Nat.ne_of_lt h.2
  have ex : ((expField w:ℤ)-1023) = ((expField w-1:Nat):ℤ)-1074+52 := by omega
  have mag : UnpackSource.normalMagnitude (expField w) (fracField w) = (magnitudeUnits w:ℚ)*unit := by
    unfold UnpackSource.normalMagnitude magnitudeUnits unit pow2
    rw [ex,zpow_add₀ (by norm_num : (2:ℚ)≠0),zpow_sub₀ (by norm_num : (2:ℚ)≠0)]
    push_cast
    rw [zpow_natCast]
    norm_num
    ring
  rw [cases64]
  simp only [he,hf,ite_false,mag,units,signed]
  cases signField w <;> simp

theorem sum_units (x y) (a : Normal x) (b : Normal y) :
    sum x y = ((units x+units y:ℤ):ℚ)*unit := by
  rw [sum,normal_value x a,normal_value y b,Int.cast_add,add_mul]

def Domain (x y : UInt64) : Prop :=
  Normal x ∧ Normal y ∧ signField x≠signField y ∧ 0 < |sum x y| ∧ |sum x y|<pow2 (-1022)

def fraction (x y : UInt64) := (units x+units y).natAbs

theorem on_lattice (x y) (h : Domain x y) :
    0<fraction x y ∧ fraction x y<2^52 ∧ |sum x y|=(fraction x y:ℚ)*unit := by
  have absUnits : |((units x+units y : ℤ):ℚ)| = (fraction x y:ℚ) := by
    unfold fraction
    rw [← Int.cast_abs]
    calc
      _ = (((units x+units y).natAbs : ℤ):ℚ) := congrArg (fun z : ℤ => (z:ℚ)) (Int.natCast_natAbs _).symm
      _ = _ := Int.cast_natCast _
  have val : |sum x y|=(fraction x y:ℚ)*unit := by
    rw [sum_units x y h.1 h.2.1,abs_mul,absUnits,abs_of_pos unit_pos]
  obtain ⟨_,_,_,pos,hi⟩ := h
  rw [val] at pos hi
  rw [←normal_cutoff] at hi
  have p : (0:ℚ)<fraction x y := (mul_pos_iff_of_pos_right unit_pos).mp pos
  have u : (fraction x y:ℚ)<2^52 := (mul_lt_mul_iff_left₀ unit_pos).mp hi
  exact ⟨by exact_mod_cast p,by exact_mod_cast u,val⟩

end ExactTiny
