import TinyMixed

namespace ExactTiny
open SemanticFP SemanticFP.Arm SemanticFP.UnpackSource
set_option exponentiation.threshold 2048

/-- Exact halfway boundary between the greatest finite binary64 and overflow. -/
def overflowMidpoint : ℚ := ((2:ℚ)^53-1/2)*pow2 971

theorem magnitude_bounds (w : UInt64) (h : Normal w) :
    pow2 (-1022)≤(value w).magnitude ∧ (value w).magnitude<overflowMidpoint := by
  have lo : (-1022:ℤ)≤ (expField w:ℤ)-1023 := by have := h.1; omega
  have hi : (expField w:ℤ)-1023≤1023 := by have := h.2; omega
  have xl : pow2 (-1022)≤pow2 ((expField w:ℤ)-1023) := zpow_le_zpow_right₀ (by norm_num : (1:ℚ)≤2) lo
  have xu : pow2 ((expField w:ℤ)-1023)≤pow2 1023 := zpow_le_zpow_right₀ (by norm_num : (1:ℚ)≤2) hi
  have fr : (fracField w:ℚ)≤(2:ℚ)^52-1 := by
    have ff : fracField w<2^52 := Nat.mod_lt _ (by decide)
    norm_num at ff ⊢
    exact_mod_cast (show fracField w≤4503599627370495 by omega)
  have fm : 1≤(1:ℚ)+(fracField w:ℚ)/2^52 := by linarith [show 0≤(fracField w:ℚ)/2^52 by positivity]
  change _≤pow2 _*(1+(fracField w:ℚ)/2^52) ∧ _<_
  constructor
  · exact xl.trans (le_mul_of_one_le_right (zpow_nonneg (by norm_num) _) fm)
  · calc
      _ ≤ pow2 1023*(1+((2:ℚ)^52-1)/2^52) := mul_le_mul xu (by gcongr) (by positivity) (by unfold pow2; positivity)
      _ < overflowMidpoint := by norm_num [overflowMidpoint,pow2]

private theorem exact_vals (x y : UInt64) (a : Normal x) (b : Normal y) :
    (value x).real+(value y).real=sum x y := by
  rw [(accepted_value (normal_operand x a)).2,(accepted_value (normal_operand y b)).2]; rfl

theorem magnitude_opposite {x y} (a : Normal x) (b : Normal y) (op : signField x≠signField y) :
    |sum x y|<overflowMidpoint := by
  obtain ⟨_,hx⟩ := magnitude_bounds x a
  obtain ⟨_,hy⟩ := magnitude_bounds y b
  have nx := unpack_magnitude_nonneg (normal_operand x a)
  have ny := unpack_magnitude_nonneg (normal_operand y b)
  rw [←exact_vals x y a b]
  change |signed (signField x) (value x).magnitude+signed (signField y) (value y).magnitude|<_
  cases sx : signField x <;> cases sy : signField y <;> simp [sx,sy] at op <;>
    simp only [signed,Bool.false_eq_true,ite_false,ite_true,abs_lt] <;> constructor <;> linarith

private theorem tiny_opposite {x y} (a : Normal x) (b : Normal y)
    (tiny : |sum x y|<pow2 (-1022)) : signField x≠signField y := by
  obtain ⟨hx,_⟩ := magnitude_bounds x a
  obtain ⟨hy,_⟩ := magnitude_bounds y b
  have p : 0<pow2 (-1022) := zpow_pos (by norm_num) _
  rw [←exact_vals x y a b] at tiny
  change |signed (signField x) (value x).magnitude+signed (signField y) (value y).magnitude|<_ at tiny
  intro same
  rw [same] at tiny
  cases sy : signField y <;> simp [sy,signed,abs_lt] at tiny <;> linarith

theorem old_iff_range {x y} (a : Normal x) (b : Normal y) :
    admissible .add x y ↔ SemanticFP.normalMagnitude |sum x y| := by
  constructor
  · intro ok
    obtain ⟨u,v,hu,hv,r⟩ := exact_range_of_admissible ok
    change SemanticFP.normalMagnitude |u.real+v.real| at r
    simpa only [(accepted_value hu).2,(accepted_value hv).2,sum] using r
  · intro r
    refine ⟨value x,value y,normal_operand x a,normal_operand y b,?_⟩
    change InRange |(value x).real+(value y).real|
    rw [exact_vals x y a b]
    exact (magnitude_characterization _ (abs_nonneg _)).2 r

private theorem finite_round (s : Bool) (m : ℚ) (hm : 0 ≤ m) (w : UInt64) (ix : Bool)
    (r : round64 s m=some (w,ix)) : (unpack w false).cls=.zero ∨ (unpack w false).cls=.nonzero := by
  by_cases zero : m=0
  · subst m
    simp [round64] at r
    obtain ⟨rfl,rfl⟩ := r
    left
    rw [cases64]; cases s <;> rfl
  · have src := (RoundSource.round_agrees s m hm).trans r
    exact (accepted_value (rounded_word_value s m (lt_of_le_of_ne hm (Ne.symm zero)) w ix src)).1

private theorem finite_add {x y w ix} (a : Normal x) (b : Normal y)
    (eq : sourceBinary .add x y=some (w,ix)) : (unpack w false).cls=.zero ∨ (unpack w false).cls=.nonzero := by
  rw [←binary_source_agrees,binary64,normal_operand x a,normal_operand y b] at eq
  change calculate .add (value x) (value y)=some (w,ix) at eq
  exact finite_round _ _ (abs_nonneg _) w ix eq

/-- The actual repaired lane returns a finite nearest word for every normal
    pair below the source overflow midpoint, including either sign of exact tiny. -/
theorem returned_nearest {x y} (a : Normal x) (b : Normal y) (fpsr : Nat) (h : |sum x y|<overflowMidpoint) :
    ∃ (w : UInt64) (ix : Bool), lane x y fpsr=some (w,if ix then fpsr ||| 16 else fpsr) ∧
      ((unpack w false).cls=.zero ∨ (unpack w false).cls=.nonzero) ∧
      ∀ other : UInt64, ((unpack other false).cls=.zero ∨ (unpack other false).cls=.nonzero) →
        |sum x y-(unpack w false).value|≤|sum x y-(unpack other false).value| := by
  by_cases d : Domain x y
  · refine ⟨tinyWord x y,false,new_lane x y fpsr d,Or.inr (returned_value x y d).1,?_⟩
    intro other _
    simp [tinyWord,(returned_value x y d).2.1]
  · have r : SemanticFP.normalMagnitude |sum x y| := by
      by_cases zero : |sum x y|=0
      · exact Or.inl zero
      · right
        refine ⟨?_,h⟩
        by_contra! below
        exact d ⟨a,b,tiny_opposite a b below,lt_of_le_of_ne (abs_nonneg _) (Ne.symm zero),below⟩
    have adm := (old_iff_range a b).2 r
    obtain ⟨⟨w,ix⟩,eq⟩ := (admitted_iff_return _ _ _).1 adm
    rw [binary_source_agrees] at eq
    refine ⟨w,ix,?_,finite_add a b eq,?_⟩
    · rw [old_lane x y fpsr adm]
      simp [oldLane,eq,RegisterSource.inexact_eq,updateFPSR]
    · intro other finite
      have near := word_accurate .add x y (value x) (value y) w ix (normal_operand x a) (normal_operand y b) eq other finite
      simpa only [exactBinary,exact_vals x y a b] using near

theorem opposite_nearest {x y} (a : Normal x) (b : Normal y) (op : signField x≠signField y) (fpsr : Nat) :
    ∃ (w : UInt64) (ix : Bool), lane x y fpsr=some (w,if ix then fpsr ||| 16 else fpsr) ∧
      ((unpack w false).cls=.zero ∨ (unpack w false).cls=.nonzero) ∧
      ∀ other : UInt64, ((unpack other false).cls=.zero ∨ (unpack other false).cls=.nonzero) →
        |sum x y-(unpack w false).value|≤|sum x y-(unpack other false).value| :=
  returned_nearest a b fpsr (magnitude_opposite a b op)

theorem returns_iff {x y} (a : Normal x) (b : Normal y) (fpsr : Nat) :
    (∃ z, lane x y fpsr=some z) ↔ |sum x y|<overflowMidpoint := by
  constructor
  · rintro ⟨z,eq⟩
    by_cases d : Domain x y
    · exact magnitude_opposite a b d.2.2.1
    · simp only [lane,d,ite_false] at eq
      cases src : sourceBinary .add x y with
      | none => simp [oldLane,src] at eq
      | some v =>
        rw [←binary_source_agrees] at src
        have adm := (admitted_iff_return _ _ _).2 ⟨v,src⟩
        obtain zero|ok := (old_iff_range a b).1 adm
        · rw [zero]; norm_num [overflowMidpoint,pow2]
        · exact ok.2
  · intro h
    obtain ⟨w,ix,r,_⟩ := returned_nearest a b fpsr h
    exact ⟨_,r⟩

#print axioms opposite_nearest
#print axioms returns_iff
end ExactTiny
