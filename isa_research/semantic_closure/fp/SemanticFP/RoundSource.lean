import SemanticFP.NormalizeSource

namespace SemanticFP.RoundSource
open Procedure SemanticFPInput NormalizeSource Arm

structure Finish where
  biasAdd : Nat
  carryExp : Nat
  carryAdd : Nat
  carryDiv : Nat
  cutoffSub : Nat
  deriving DecidableEq, Repr

/-- Finish the same procedure after the second loop. The fixed N=64, FZ=0,
TIEEVEN normal-result specialization enters the IEEE packing branch. -/
def suffixParser : Reader Finish := do
  expect 4 (tokens! "if ( ( fpcr . FZ == '1' && N != 16 ) || ( fpcr . FZ16 == '1' && N == 16 ) ) && exponent < minimum_exp then")
  skipUntaken 4
  let bias ← nat (← one 4 (tokens! "biased_exp = Max ( exponent - minimum_exp + ? , 0 ) ;"))
  expect 4 (tokens! "if biased_exp == 0 then mantissa = mantissa / 2.0 ^ ( minimum_exp - exponent ) ;")
  expect 4 (tokens! "int_mant = RoundDown ( mantissa * 2.0 ^ F ) ;")
  expect 4 (tokens! "error = mantissa * 2.0 ^ F - Real ( int_mant ) ;")
  expect 4 (tokens! "if biased_exp == 0 && ( error != 0.0 || fpcr . UFE == '1' ) then")
  expect 8 (tokens! "FPProcessException ( FPExc_Underflow , fpcr ) ;")
  expect 4 (tokens! "case rounding of")
  expect 8 (tokens! "when FPRounding_TIEEVEN")
  expect 12 (tokens! "round_up = ( error > 0.5 || ( error == 0.5 && int_mant < 0 > == '1' ) ) ;")
  expect 12 (tokens! "overflow_to_inf = TRUE ;")
  expect 8 (tokens! "when FPRounding_POSINF")
  skipUntaken 8
  expect 8 (tokens! "when FPRounding_NEGINF")
  skipUntaken 8
  expect 8 (tokens! "when FPRounding_ZERO , FPRounding_ODD")
  skipUntaken 8
  expect 4 (tokens! "if round_up then")
  expect 8 (tokens! "int_mant = int_mant + 1 ;")
  expect 8 (tokens! "if int_mant == 2 ^ F then")
  let e ← nat (← one 12 (tokens! "biased_exp = ? ;"))
  expect 8 (tokens! "if int_mant == 2 ^ ( F + 1 ) then")
  let [add,div] ← takeRow 12 (tokens! "biased_exp = biased_exp + ? ; int_mant = int_mant DIV ? ;") | failure
  expect 4 (tokens! "if error != 0.0 && rounding == FPRounding_ODD then")
  skipUntaken 4
  expect 4 (tokens! "if N != 16 || fpcr . AHP == '0' then")
  let sub ← nat (← one 8 (tokens! "if biased_exp >= 2 ^ E - ? then"))
  expect 12 (tokens! "result = if overflow_to_inf then FPInfinity ( sign ) else FPMaxNormal ( sign ) ;")
  expect 12 (tokens! "FPProcessException ( FPExc_Overflow , fpcr ) ;")
  expect 12 (tokens! "error = 1.0 ;")
  expect 8 (tokens! "else")
  expect 12 (tokens! "result = sign : biased_exp < E - 1 : 0 > : int_mant < F - 1 : 0 > : Zeros ( N - ( E + F + 1 ) ) ;")
  expect 4 (tokens! "else")
  skipUntaken 4
  expect 4 (tokens! "if error != 0.0 then")
  expect 8 (tokens! "FPProcessException ( FPExc_Inexact , fpcr ) ;")
  expect 4 (tokens! "return result ;")
  expect 0 (tokens! "bits ( N ) FPRound ( real op , FPCRType fpcr )")
  expect 4 (tokens! "return FPRound ( op , fpcr , FPRoundingMode ( fpcr ) ) ;")
  return ⟨bias,e,← nat add,← nat div,sub⟩

def parse (rows : List Row) := readAll (prefixParser *> suffixParser) rows
def expected : Finish := ⟨1,1,1,2,1⟩
set_option maxRecDepth 65536
set_option cbv.maxSteps 6000000
theorem source_parses : parse rowsFPRound = some expected := by cbv
def finish := (parse rowsFPRound).get (by rw [source_parses]; rfl)
theorem finish_eq : finish = expected := by simp [finish,source_parses]

/-- Execute the in-range case of the parsed rounding body. Out-of-fragment
exponent and overflow branches return none to the existing restricted caller. -/
def pack (neg : Bool) (mant : ℚ) (e : ℤ) : Option (UInt64 × Bool) :=
  let p := NormalizeSource.program
  let s := finish
  let limit := 2^p.expBits-s.cutoffSub
  let first := -(p.minExp:ℤ)
  let last := (limit:ℤ) - p.minExp - s.biasAdd - 1
  if e<first ∨ last<e then none else
  let biased := max (e-first+s.biasAdd) 0
  let u := mant*(2:ℚ)^p.fracBits
  let q := ⌊u⌋₊
  let err := u-(q:ℚ)
  let up := Clause.eval err q SemanticFPInput.roundClause
  let n := if up then q+1 else q
  let b := if up && n=2^p.fracBits then (s.carryExp:ℤ) else biased
  let carry := up && n=2^(p.fracBits+1)
  let b := if carry then b+s.carryAdd else b
  let j := if carry then n/s.carryDiv else n
  if b≥(limit:ℤ) then none else
    let bits := (if neg then 2^(p.expBits+p.fracBits) else 0) + b.toNat * 2^p.fracBits + j%2^p.fracBits
    some (bits.toUInt64,decide (err≠0))

def round (sign : Bool) (m : ℚ) : Option (UInt64 × Bool) :=
  if h : 0<m then
    let n := normalized m h
    pack (if sign then NormalizeSource.program.negative else NormalizeSource.program.positive) n.val.1 n.val.2
  else if m=0 then some (zeroBits sign,false) else none

end SemanticFP.RoundSource
