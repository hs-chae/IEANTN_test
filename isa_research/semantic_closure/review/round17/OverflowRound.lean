import OverflowRules

namespace AddOverflow
open SemanticFP SemanticFP.Arm ExactTiny
set_option exponentiation.threshold 2048

def exponentAfter (p : NormalizeSource.Program) (f : RoundSource.Finish) (mant : ℚ) (e : ℤ) : ℤ :=
  let u := mant*2^p.fracBits
  let q := ⌊u⌋₊
  let up := Clause.eval (u-(q:ℚ)) q SemanticFPInput.roundClause
  let n := if up then q+1 else q
  let biased := max (e+(p.minExp:ℤ)+f.biasAdd) 0
  let be := if up && n=2^p.fracBits then (f.carryExp:ℤ) else biased
  if up && n=2^(p.fracBits+1) then be+f.carryAdd else be

def pack (sign : Bool) (mant : ℚ) (e : ℤ) (fpsr : Nat) : Option (UInt64 × Nat) := do
  let p := NormalizeSource.program
  let f := RoundSource.finish
  guard (-(p.minExp:ℤ) ≤ e)
  let exp := exponentAfter p f mant e
  guard (exp ≥ (2^p.expBits-f.cutoffSub:Nat))
  effect policy sign 0 fpsr

def round (sign : Bool) (m : ℚ) (fpsr : Nat) : Option (UInt64 × Nat) := do
  guard (ModeSource.decode 0=some .even)
  if good : 0 < m then
    let v := NormalizeSource.normalized m good
    pack (if sign then NormalizeSource.program.negative else NormalizeSource.program.positive) v.val.1 v.val.2 fpsr
  else none

private theorem exp_eq (mant : ℚ) (e : ℤ) (low : 1 ≤ mant) (high : mant < 2) (ep : 1023 ≤ e) :
    exponentAfter NormalizeSource.expected RoundSource.expected mant e =
      e+1023+(if roundMantissa (mant*2^52)=2^53 then 1 else 0) := by
  let u := mant*2^52
  let q := ⌊u⌋₊
  let up := Clause.eval (u-(q:ℚ)) q SemanticFPInput.roundClause
  have nn : 0 ≤ u := by dsimp [u]; linarith
  have lq : 2^52 ≤ q := (Nat.le_floor_iff nn).2 (by dsimp [u]; norm_num; linarith)
  have hq : q<2^53 := (Nat.floor_lt nn).2 (by dsimp [u]; norm_num; linarith)
  have bias : max (e+1022+1) 0=e+1023 := by omega
  change (let n := if up then q+1 else q
          let be := if up && n=2^52 then (1:ℤ) else max (e+1022+1) 0
          if up && n=2^53 then be+1 else be) =
    e+1023+(if (if up then q+1 else q)=2^53 then 1 else 0)
  dsimp only
  rw [bias]
  cases heu : up
  · simp; omega
  · have neq : q+1≠2^52 := by omega
    simp only [ite_true,Bool.true_and,decide_eq_true_eq,neq,ite_false]
    split <;> omega

theorem threshold_pos : 0<overflowMidpoint := by norm_num [overflowMidpoint,pow2]

/-- At the upper tie the strict normal-range characterization already counts
    the odd maximal mantissa as a carry. Above the top binade the exponent
    alone suffices. No assumption that the initial mantissa was inexact occurs. -/
theorem round_large (sign : Bool) (m : ℚ) (fpsr : Nat) (large : overflowMidpoint ≤ m) :
    round sign m fpsr=some (infinity sign,(fpsr ||| 4) ||| 16) := by
  have pos := lt_of_lt_of_le threshold_pos large
  have lower : pow2 1023 ≤ m := (show pow2 1023 ≤ overflowMidpoint by norm_num [overflowMidpoint,pow2]).trans large
  have e : 1023 ≤ exponent m := (Int.zpow_le_iff_le_log (b:=2) (by decide) pos).mp lower
  let v := NormalizeSource.normalized m pos
  obtain ⟨ee,mm⟩ := NormalizeSource.normalization_spec v.property
  obtain ⟨a,b,up,down⟩ := v.property
  rw [NormalizeSource.program_eq] at up down
  obtain ⟨ml,mh⟩ := ((NormalizeSource.second_iff ..).1 down).interval ((NormalizeSource.first_iff ..).1 up).end_ge
  have ewide : 1023 ≤ v.val.2 := ee ▸ e
  have form := exp_eq v.val.1 v.val.2 ml mh ewide
  have outside : ¬InRange m := by
    rw [magnitude_characterization _ pos.le]
    intro good
    obtain z| ⟨_,bound⟩ := good
    · exact pos.ne' z
    · exact (not_lt_of_ge large) bound
  have actual : 2047 ≤ exponentAfter NormalizeSource.expected RoundSource.expected v.val.1 v.val.2 := by
    rw [form,mm,ee]
    by_cases beyond : 1023<exponent m
    · split <;> omega
    · have top : exponent m=1023 := by omega
      have carry : roundMantissa (m/pow2 (exponent m)*2^52) = 2^53 := by
        by_contra nc
        exact outside (Or.inr ⟨by omega,by omega,Or.inr nc⟩)
      rw [carry]; simp [top]
  have low : -(1022:ℤ) ≤ v.val.2 := by omega
  rw [round]
  simp only [ModeSource.default_even,guard_true,dif_pos pos]
  change pack _ v.val.1 v.val.2 fpsr=_
  rw [pack,NormalizeSource.program_eq,RoundSource.finish_eq]
  change (do
    guard (-(1022:ℤ) ≤ v.val.2)
    guard (exponentAfter NormalizeSource.expected RoundSource.expected v.val.1 v.val.2 ≥ 2047)
    effect policy (if sign then true else false) 0 fpsr)=_
  simp [low,actual,effect_eq]

end AddOverflow
