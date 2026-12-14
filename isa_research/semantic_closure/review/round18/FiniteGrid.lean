import OverflowObserve

namespace RawAdd
open ExactTiny SemanticFP SemanticFP.Arm SemanticFP.UnpackSource
set_option exponentiation.threshold 2048

def Finite (w : UInt64) := (unpack w false).cls=.zero ∨ (unpack w false).cls=.nonzero

theorem finite_iff (w : UInt64) : Finite w ↔ expField w<2047 := by
  have le : expField w<2048 := Nat.mod_lt _ (by decide)
  by_cases z : expField w=0
  · simp [Finite,cases64,z]; split <;> simp
  by_cases top : expField w=2047
  · simp [Finite,cases64,top]; split <;> (try split) <;> simp
  · have h : expField w<2047 := by omega
    simp [Finite,cases64,z,top,h]

def counts (w : UInt64) : ℤ :=
  if expField w=0 then
    if signField w then -(fracField w:ℤ) else fracField w
  else units w

theorem finite_units {w : UInt64} (h : Finite w) : (unpack w false).value=(counts w:ℚ)*unit := by
  by_cases z : expField w=0
  · rw [cases64]
    have sf : subMagnitude (fracField w)=(fracField w:ℚ)*unit := by
      unfold subMagnitude; rw [←normal_cutoff]; ring
    by_cases f : fracField w=0 <;> cases s : signField w <;> simp [z,f,s,sf,counts,signed]
  · simpa [counts,z] using normal_value w ⟨Nat.pos_of_ne_zero z,(finite_iff w).1 h⟩

def frac (x y : UInt64) := (counts x+counts y).natAbs

theorem grid {x y} (a : Finite x) (b : Finite y) :
    |sum x y|=(frac x y:ℚ)*unit := by
  have z : |((counts x+counts y:ℤ):ℚ)|=(frac x y:ℚ) := by
    rw [← Int.cast_abs]
    calc
      _ = (((counts x+counts y).natAbs:ℤ):ℚ) := congrArg (fun i : ℤ => (i:ℚ)) (Int.natCast_natAbs _).symm
      _ = _ := Int.cast_natCast _
  rw [sum,finite_units a,finite_units b,←add_mul,←Int.cast_add,abs_mul,z,abs_of_pos unit_pos]

theorem tiny {x y} (a : Finite x) (b : Finite y) (low : 0 < |sum x y|) (high : |sum x y|<pow2 (-1022)) :
    0<frac x y ∧ frac x y<2^52 := by
  rw [grid a b] at low high
  rw [←normal_cutoff] at high
  exact ⟨by exact_mod_cast (mul_pos_iff_of_pos_right unit_pos).1 low,
    by exact_mod_cast (mul_lt_mul_iff_left₀ unit_pos).1 high⟩

end RawAdd
