import RawAccuracy

namespace RawAdd
open SemanticFP SemanticFP.Arm SemanticFP.UnpackSource ExactTiny
set_option exponentiation.threshold 2048

private theorem integral_round (u : ℚ) (h : 0≤u) :
    u=(roundMantissa u:ℚ) ↔ u=(⌊u⌋₊:ℚ) := by
  let k := ⌊u⌋₊
  have hi : u<(k:ℚ)+1 := Nat.lt_floor_add_one _
  have lo : (k:ℚ)≤u := Nat.floor_le h
  rw [mantissa_formula]
  change u=((if u-k>1/2 ∨ (u-k=1/2 ∧ k%2=1) then k+1 else k:Nat):ℚ) ↔ u=(k:ℚ)
  split_ifs with up
  · push_cast
    constructor
    · intro eq; linarith
    · intro eq; exfalso; rcases up with higher|⟨tie,_⟩ <;> linarith
  · rfl

private theorem inexact_code {s : Bool} {m : ℚ} {w : UInt64} {ix : Bool} (pos : 0 < m)
    (src : RoundSource.fromDefault s m=some (w,ix)) :
    ix=decide (signed s m≠(unpack w false).value) := by
  let e := exponent m
  let u := m/pow2 e*2^52
  let k := roundMantissa u
  have raw := (RoundSource.round_agrees s m pos.le).symm.trans src
  have event : ix=decide (u≠(⌊u⌋₊:ℕ)) := by
    simp only [round64,pos.ne',ite_false] at raw
    split_ifs at raw <;> first | contradiction | exact (congrArg Prod.snd (Option.some.inj raw)).symm
  have out := (accepted_value (rounded_word_value s m pos w ix src)).2
  change signed s (cell e k)=(unpack w false).value at out
  have scale : 0 < pow2 e / 2^52 := div_pos (zpow_pos (by norm_num) _) (by norm_num)
  have product : u*(pow2 e/2^52)=m := by
    have nz := ne_of_gt (zpow_pos (by norm_num : (0:ℚ)<2) e : 0<pow2 e)
    dsimp [u]; field_simp [nz] <;> exact div_self nz
  have nonneg : 0≤u := by dsimp [u]; exact mul_nonneg (div_nonneg pos.le (zpow_nonneg (by norm_num) _)) (by norm_num)
  have equal : m=cell e k ↔ u=(⌊u⌋₊:ℚ) := calc
    _ ↔ u=(k:ℚ) := by
      change m=(k:ℚ)*(pow2 e/2^52) ↔ _
      conv_lhs => rw [←product]
      exact mul_left_inj' (ne_of_gt scale)
    _ ↔ _ := integral_round u nonneg
  rw [event,←out]
  cases s <;> simp [signed,equal]

theorem finite_ixc {x y w fpsr t} (a : Finite x) (b : Finite y) (below : |sum x y|<overflowMidpoint)
    (actual : lane x y fpsr=some (w,t)) :
    t.testBit 4=(fpsr.testBit 4 || decide ((unpack w false).value≠sum x y)) := by
  by_cases tiny : |sum x y|<pow2 (-1022)
  · obtain ⟨v,eq,exactValue⟩ := tiny_sticky a b tiny fpsr
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (actual.symm.trans eq))
    simp [exactValue]
  have pos : 0 < |sum x y| := (zpow_pos (by norm_num : (0:ℚ)<2) (-1022:ℤ)).trans_le (le_of_not_gt tiny)
  obtain ⟨v,ix,src,done⟩ := normal_round (le_of_not_gt tiny) below fpsr
  rw [finite_nonzero a b (abs_pos.mp pos) fpsr] at actual
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (actual.symm.trans done))
  have sign : signed (decide (sum x y<0)) |sum x y|=sum x y := by
    by_cases n : sum x y<0 <;> simp [n,signed,abs_of_neg,abs_of_nonneg,le_of_not_gt]
  have pred := inexact_code pos src
  rw [sign] at pred
  rw [pred]
  by_cases equal : (unpack w false).value=sum x y
  · simp [equal]
  · simp [equal,Ne.symm equal,Nat.testBit_or,show Nat.testBit 16 4=true from rfl]

end RawAdd
