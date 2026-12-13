import SemanticFPInput.ArmFP
import Mathlib.Data.Int.Log
import Mathlib.Data.Rat.Floor

/-! Arm A64 v8.6 2019-12, shared_pseudocode.xml. Source-reviewed rational
specialization of the binary64 helpers at FPCR=0. Rational inputs embed exactly
in the ASL reals. Non-normal *nonzero* unrounded magnitudes, infinities, NaNs,
subnormal operands, zero divisors and overflow after rounding are outside
this partial reference. See the XML binding and the normalization theorems. -/
namespace SemanticFP.Arm

def pow2 (i : ℤ) : ℚ := (2 : ℚ) ^ i

def signed (s : Bool) (x : ℚ) : ℚ := if s then -x else x

structure Value where
  sign : Bool
  magnitude : ℚ

def Value.real (a : Value) : ℚ := signed a.sign a.magnitude

def unpack64 (bits : UInt64) : Option Value :=
  let u := bits.toNat
  let sign := decide (2^63 ≤ u)
  let exp : ℕ := u / 2^52 % 2048
  let frac : ℕ := u % 2^52
  if exp = 0 then
    if frac = 0 then some ⟨sign,0⟩ else none
  else if exp = 2047 then none
  else some ⟨sign,pow2 ((exp : ℤ)-1023) * (1 + (frac : ℚ) / 2^52)⟩

def zeroBits (neg : Bool) : UInt64 :=
  if neg then 0x8000000000000000 else 0

/-- FPRoundBase's two normalization loops establish 1 ≤ m < 2 with the
input magnitude invariant under m ↦ 2m or m/2 and the opposite exponent change. -/
def exponent (m : ℚ) : ℤ := Int.log 2 m

def roundMantissa (u : ℚ) : ℕ :=
  let q := ⌊u⌋₊
  let error := u - q
  if Clause.eval error q SemanticFPInput.roundClause then q+1 else q

theorem mantissa_formula (u : ℚ) :
    roundMantissa u =
      let q := ⌊u⌋₊
      let error := u - q
      if error > 1/2 ∨ (error = 1/2 ∧ q%2=1) then q+1 else q := by
  simp only [roundMantissa,SemanticFPInput.clause_eq,Clause.tieEven_eval,decide_eq_true_eq]

def round64 (neg : Bool) (m : ℚ) : Option (UInt64 × Bool) :=
  if m = 0 then some (zeroBits neg,false)
  else
    let e := exponent m
    if e < -1022 ∨ 1023 < e then none
    else
      let u := m / pow2 e * 2^52
      let rounded := roundMantissa u
      let advance := rounded = 2^53
      let exp := e+1023+(if advance then 1 else 0)
      if exp ≥ 2047 then none
      else
        let bits := (if neg then 2^63 else 0) + exp.toNat*2^52 +
          ((if advance then rounded/2 else rounded) % 2^52)
        some (bits.toUInt64, decide (u ≠ (⌊u⌋₊ : ℕ)))

/-- AArch64 FPProcessException, cumulative bit 4 (IXC), enable bit 12 clear. -/
def updateFPSR (old : ℕ) (inexact : Bool) : ℕ :=
  if inexact then old ||| (1 <<< 4) else old

end SemanticFP.Arm

namespace SemanticFP.Arm

inductive Operator | add | sub | mul | div deriving DecidableEq, Repr

def calculate (op : Operator) (a b : Value) : Option (UInt64 × Bool) :=
  match op with
  | .mul => round64 (xor a.sign b.sign) (a.magnitude * b.magnitude)
  | .div => if b.magnitude = 0 then none
      else round64 (xor a.sign b.sign) (a.magnitude / b.magnitude)
  | .add | .sub =>
    let secondSign := xor b.sign (decide (op = .sub))
    let result := a.real + signed secondSign b.magnitude
    let neg := if result = 0 then a.sign && secondSign else decide (result < 0)
    round64 neg |result|

def binary64 (op : Operator) (x y : UInt64) : Option (UInt64 × Bool) := do
  let a ← unpack64 x
  let b ← unpack64 y
  calculate op a b

def compare64 (x y : UInt64) : Option ℕ := do
  let a ← unpack64 x
  let b ← unpack64 y
  return if a.real = b.real then 6 else if a.real < b.real then 8 else 2

end SemanticFP.Arm
