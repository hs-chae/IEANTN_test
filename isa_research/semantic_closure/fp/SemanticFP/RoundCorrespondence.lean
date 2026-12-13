import SemanticFP.RoundSource
import SemanticFP.ModeSource

namespace SemanticFP.RoundSource
open Arm NormalizeSource
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

private def decision (u : ℚ) := Clause.eval (u-(⌊u⌋₊:ℕ)) ⌊u⌋₊ SemanticFPInput.roundClause

private theorem transitions (u : ℚ) (lo : (2:ℚ)^52≤u) (hi : u<(2:ℚ)^53) :
    (decision u && decide (roundMantissa u = 2^52)) = false ∧
    (decision u && decide (roundMantissa u = 2^53)) = decide (roundMantissa u=2^53) := by
  have nn : 0≤u := le_trans (by norm_num) lo
  have ql : 2^52 ≤ ⌊u⌋₊ := (Nat.le_floor_iff nn).2 (by exact_mod_cast lo)
  have qh : ⌊u⌋₊ < 2^53 := (Nat.floor_lt nn).2 (by exact_mod_cast hi)
  change (decision u && decide ((if decision u then ⌊u⌋₊+1 else ⌊u⌋₊)=2^52)) = false ∧
    (decision u && decide ((if decision u then ⌊u⌋₊+1 else ⌊u⌋₊)=2^53)) =
      decide ((if decision u then ⌊u⌋₊+1 else ⌊u⌋₊)=2^53)
  cases decision u <;> simp <;> omega

private def packedReference (neg : Bool) (mant : ℚ) (e : ℤ) : Option (UInt64 × Bool) :=
  if e < -1022 ∨ 1023 < e then none
  else
    let u := mant*2^52
    let n := roundMantissa u
    let advance := n = 2^53
    let b := e+1023+(if advance then 1 else 0)
    if b≥2047 then none else
      some (((if neg then 2^63 else 0)+b.toNat*2^52+((if advance then n/2 else n)%2^52)).toUInt64,
        decide (u ≠ (⌊u⌋₊:ℕ)))

theorem pack_eq (neg : Bool) (mant : ℚ) (e : ℤ) (lo : 1≤mant) (hi : mant<2) :
    pack neg mant e = packedReference neg mant e := by
  let u := mant*2^52
  let n := roundMantissa u
  have ulo : (2:ℚ)^52 ≤ u := by dsimp [u]; linarith
  have uhi : u < (2:ℚ)^53 := by dsimp [u]; linarith
  obtain ⟨small,carry⟩ := transitions u ulo uhi
  have err : decide (u-(⌊u⌋₊:ℕ)≠0) = decide (u≠(⌊u⌋₊:ℕ)) := by simp only [ne_eq,sub_eq_zero]
  unfold pack
  rw [program_eq,finish_eq]
  change (if e < -1022 ∨ 1023 < e then none else
    let b := max (e- -(1022:ℤ)+1) 0
    let b := if decision u && decide (n=2^52) then (1:ℤ) else b
    let c := decision u && decide (n=2^53)
    let ex := if c then b+1 else b
    let j := if c then n/2 else n
    if ex≥2047 then none else some (((if neg then 2^63 else 0)+ex.toNat*2^52+j%2^52).toUInt64,
      decide (u-(⌊u⌋₊:ℕ)≠0))) = _
  by_cases outside : e < -1022 ∨ 1023 < e
  · simp [outside,packedReference]
  have be : max (e - -(1022:ℤ)+1) 0 = e+1023 := by omega
  change (decision u && decide (n=2^52)) = false at small
  change (decision u && decide (n=2^53)) = decide (n=2^53) at carry
  simp only [outside,ite_false,small,carry,Bool.false_eq_true,be,err,decide_eq_true_eq]
  by_cases c : roundMantissa (mant*2^52)=2^53 <;>
    simp only [packedReference,outside,ite_false,n,u,c,ite_true,add_zero]

def fromDefault (neg : Bool) (m : ℚ) : Option (UInt64 × Bool) :=
  if ModeSource.decode 0 = some .even then round neg m else none

theorem round_agrees (neg : Bool) (m : ℚ) (hm : 0≤m) : fromDefault neg m = round64 neg m := by
  rw [fromDefault,ModeSource.default_even]
  simp only [ite_true]
  by_cases z : m=0
  · subst m; simp [round,round64]
  have p := lt_of_le_of_ne hm (Ne.symm z)
  rw [round,dif_pos p]
  let v := normalized m p
  have h := v.property
  obtain ⟨exp,mant⟩ := normalization_spec h
  obtain ⟨a,b,up,down⟩ := h
  rw [program_eq] at up down
  have bounds := ((second_iff ..).1 down).interval ((first_iff ..).1 up).end_ge
  change pack (if neg then program.negative else program.positive) v.1.1 v.1.2 = _
  rw [pack_eq _ _ _ bounds.1 bounds.2,mant,exp,program_eq]
  cases neg <;> simp only [NormalizeSource.expected,Bool.false_eq_true,ite_false,ite_true,round64,
    z,packedReference]

theorem abs_agrees (neg : Bool) (x : ℚ) : fromDefault neg |x| = round64 neg |x| :=
  round_agrees _ _ (abs_nonneg _)

end SemanticFP.RoundSource
