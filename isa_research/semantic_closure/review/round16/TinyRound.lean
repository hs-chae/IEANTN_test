import Lattice

namespace ExactTiny
open SemanticFP SemanticFP.Arm
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

def bits (sign : Bool) (q : Nat) : UInt64 := ((if sign then 2^63 else 0)+q).toUInt64

private def raised (exc : StatusSource.Exception) (fpcr : UInt32) (fpsr : Nat) : Option Nat := do
  let .a64 status ← RegisterSource.a64 exc fpcr fpsr | none
  return status

/-- Execute the non-flushing, biased-exponent-zero branch of the parsed
    FPRoundBase procedure. The exact-fragment classifier is applied to the
    resulting rounding error; the two exception guards have different tests. -/
def finish (sign : Bool) (mant : ℚ) (e : ℤ) (fpcr : UInt32) (fpsr : Nat) :
    Option (UInt64 × Nat) := do
  let p := NormalizeSource.program
  let s := RoundSource.finish
  let c := RegisterSource.controls fpcr
  guard (fpcr=0 && !c.flush)
  let emin := -(p.minExp:ℤ)
  let biased := max (e-emin+s.biasAdd) 0
  guard (biased=0)
  let u := mant / pow2 (emin-e) * (2:ℚ)^p.fracBits
  let q := ⌊u⌋₊
  let error := u-(q:ℚ)
  let post ← if error≠0 ∨ c.ufcTrap then raised .underflow fpcr fpsr else some fpsr
  let up := Clause.eval error q SemanticFPInput.roundClause
  let j := if up then q+1 else q
  guard (error=0 && 0<j && j<2^p.fracBits)
  let status ← if error≠0 then raised .inexact fpcr post else some post
  let result := (if sign then 2^(p.expBits+p.fracBits) else 0) + biased.toNat*2^p.fracBits + j%2^p.fracBits
  return (result.toUInt64,status)

def round (sign : Bool) (m : ℚ) (fpsr : Nat) : Option (UInt64 × Nat) := do
  guard (ModeSource.decode 0=some .even)
  if h : 0<m then
    let o := NormalizeSource.normalized m h
    finish (if sign then NormalizeSource.program.negative else NormalizeSource.program.positive) o.val.1 o.val.2 0 fpsr
  else none

private theorem scale (m : ℚ) (e : ℤ) :
    (m/pow2 e)/pow2 (-1022-e)*(2:ℚ)^52 = m/unit := by
  unfold pow2 unit
  change (m/(2:ℚ)^e)/(2:ℚ)^((-1022:ℤ)-e)*(2:ℚ)^52=m/(2:ℚ)^(-1074:ℤ)
  rw [zpow_sub₀ (by norm_num : (2:ℚ)≠0)]
  have nz : (2:ℚ)^e≠0 := zpow_ne_zero _ (by norm_num)
  field_simp

theorem round_exact (sign : Bool) (m : ℚ) (q fpsr : Nat) (hp : 0<q) (hq : q<2^52)
    (grid : m=(q:ℚ)*unit) : round sign m fpsr=some (bits sign q,fpsr) := by
  have positive : 0<m := grid ▸ mul_pos (by exact_mod_cast hp) unit_pos
  have top : m<pow2 (-1022) := by
    rw [grid,←normal_cutoff]; exact mul_lt_mul_of_pos_right (by exact_mod_cast hq) unit_pos
  have exponentLt : exponent m < -1022 := by
    by_contra! bad
    exact (not_le_of_gt top) ((Int.zpow_le_iff_le_log (b:=2) (by decide) positive).mpr bad)
  let v := NormalizeSource.normalized m positive
  have hnorm := NormalizeSource.normalization_spec v.property
  have val : v.val.1/pow2 (-1022-v.val.2)*(2:ℚ)^52=(q:ℚ) := by
    rw [hnorm.2,scale,grid]; field_simp [ne_of_gt unit_pos]
  have bzero : max (v.val.2- (-1022:ℤ)+1) 0=0 := by rw [hnorm.1]; omega
  have noUp : Clause.eval 0 q SemanticFPInput.roundClause=false := by
    rw [SemanticFPInput.clause_eq,Clause.tieEven_eval]
    norm_num
  have control := RegisterSource.controls_eq 0
  rw [default_controls] at control
  rw [round]
  simp only [ModeSource.default_even,guard_true,Option.bind_some,dif_pos positive]
  change finish _ v.val.1 v.val.2 0 fpsr=_
  rw [finish,NormalizeSource.program_eq,RoundSource.finish_eq,control]
  change (do
    guard (true && !false)
    let b := max (v.val.2-(-1022:ℤ)+1) 0
    guard (b=0)
    let u := v.val.1/pow2 (-1022-v.val.2)*(2:ℚ)^52
    let n := ⌊u⌋₊
    let err := u-(n:ℚ)
    let post ← if err≠0 ∨ false=true then raised .underflow 0 fpsr else some fpsr
    let j := if Clause.eval err n SemanticFPInput.roundClause then n+1 else n
    guard (err=0 && 0<j && j<2^52)
    let status ← if err≠0 then raised .inexact 0 post else some post
    return (((if (if sign then true else false) then 2^63 else 0)+b.toNat*2^52+j%2^52).toUInt64,status))=_
  simp only [bzero,val,Nat.floor_natCast,sub_self,noUp,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt hq]
  have hu : q<4503599627370496 := hq
  simp [hp,hu,bits]

end ExactTiny
