import SemanticFP.UnpackCorrespondence

namespace SemanticFP.SpecialSource
open Procedure SemanticFPInput Arm

inductive Form | zero | infinity | maximum | defaultNaN deriving DecidableEq, Repr
structure Fields where
  expWidth : Nat
  extra : Nat
  tag : Form
  deriving DecidableEq, Repr

private def sig : Form → List String
  | .zero => tokens! "FPZero ( bit sign )"
  | .infinity => tokens! "FPInfinity ( bit sign )"
  | .maximum => tokens! "FPMaxNormal ( bit sign )"
  | .defaultNaN => tokens! "FPDefaultNaN ( )"

def parser (form : Form) : Reader Fields := do
  expect 0 ((tokens! "bits ( N )") ++ sig form)
  expect 4 (tokens! "assert N IN { 16 , 32 , 64 } ;")
  let e ← nat (← one 4 (tokens! "constant integer E = ( if N == 16 then 5 elsif N == 32 then 8 else ? ) ;"))
  let extra ← nat (← one 4 (tokens! "constant integer F = N - ( E + ? ) ;"))
  match form with
  | .zero =>
    expect 4 (tokens! "exp = Zeros ( E ) ;")
    expect 4 (tokens! "frac = Zeros ( F ) ;")
  | .infinity =>
    expect 4 (tokens! "bits ( E ) exp = Ones ( E ) ;")
    expect 4 (tokens! "bits ( F ) frac = Zeros ( F ) ;")
  | .maximum =>
    expect 4 (tokens! "exp = Ones ( E - 1 ) : '0' ;")
    expect 4 (tokens! "frac = Ones ( F ) ;")
  | .defaultNaN =>
    expect 4 (tokens! "sign = '0' ;")
    expect 4 (tokens! "bits ( E ) exp = Ones ( E ) ;")
    expect 4 (tokens! "bits ( F ) frac = '1' : Zeros ( F - 1 ) ;")
  expect 4 (tokens! "return sign : exp : frac ;")
  return ⟨e,extra,form⟩

def lines : Form → List Row
  | .zero => rowsFPZero | .infinity => rowsFPInfinity
  | .maximum => rowsFPMaxNormal | .defaultNaN => rowsFPDefaultNaN
set_option cbv.maxSteps 3000000
set_option maxRecDepth 65536
theorem source_parses (form : Form) :
    readAll (parser form) (lines form) = some ⟨11,1,form⟩ := by cases form <;> cbv

def fields (f : Form) := (readAll (parser f) (lines f)).get (by rw [source_parses]; rfl)

def encode (form : Form) (sign : Bool) : UInt64 :=
  let p := fields form
  let e := p.expWidth
  let f := 64-(e+p.extra)
  let sg := if p.tag=.defaultNaN then false else sign
  let row := match p.tag with
    | .zero => (0,0)
    | .infinity => (2^e-1,0)
    | .maximum => ((2^(e-1)-1)*2,2^f-1)
    | .defaultNaN => (2^e-1,2^(f-1))
  ((if sg then 2^(e+f) else 0)+row.1*2^f+row.2).toUInt64

theorem encode_eq (form : Form) (sign : Bool) : encode form sign =
    match form with
    | .zero => zeroBits sign
    | .infinity => if sign then 0xfff0000000000000 else 0x7ff0000000000000
    | .maximum => if sign then 0xffefffffffffffff else 0x7fefffffffffffff
    | .defaultNaN => 0x7ff8000000000000 := by
  simp only [encode,fields,source_parses,Option.get_some]
  cases form <;> cases sign <;> rfl

theorem zero_eq (sign : Bool) : encode .zero sign = zeroBits sign := encode_eq _ _

end SemanticFP.SpecialSource
