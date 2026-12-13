import SemanticFP.Procedure
import SemanticFP.Loops

namespace SemanticFP.NormalizeSource
open Procedure SemanticFPInput Arm

inductive Test | lt | ge deriving DecidableEq, Repr
inductive Scale | mul | div deriving DecidableEq, Repr
inductive Adjust | add | sub deriving DecidableEq, Repr
structure Body where
  test : Test
  bound : Nat
  scale : Scale
  factor : Nat
  adjust : Adjust
  delta : Nat
  deriving DecidableEq, Repr
structure Program where
  minExp : Nat
  expBits : Nat
  fracBits : Nat
  negative : Bool
  positive : Bool
  initial : Nat
  first : Body
  second : Body
  deriving DecidableEq, Repr

private def wholeReal (s : String) : Reader Nat :=
  match s.splitOn "." with
  | [n,"0"] => nat n
  | _ => failure

def readBody : Reader Body := do
  let [rel,bound] ← takeRow 4 (tokens! "while mantissa ? ? do") | failure
  let [op,factor,adjust,delta] ← takeRow 8
    (tokens! "mantissa = mantissa ? ? ; exponent = exponent ? ? ;") | failure
  let test ← liftValue (match rel with | "<" => some Test.lt | ">=" => some .ge | _ => none)
  let scale ← liftValue (match op with | "*" => some Scale.mul | "/" => some .div | _ => none)
  let step ← liftValue (match adjust with | "+" => some Adjust.add | "-" => some .sub | _ => none)
  return ⟨test,← wholeReal bound,scale,← wholeReal factor,step,← nat delta⟩

def prefixParser : Reader Program := do
  expect 0 (tokens! "bits ( N ) FPRound ( real op , FPCRType fpcr , FPRounding rounding )")
  expect 4 (tokens! "fpcr . AHP = '0' ;")
  expect 4 (tokens! "boolean isbfloat = FALSE ;")
  expect 4 (tokens! "return FPRoundBase ( op , fpcr , rounding , isbfloat ) ;")
  expect 0 (tokens! "bits ( N ) FPRoundBase ( real op , FPCRType fpcr , FPRounding rounding , boolean isbfloat )")
  expect 4 (tokens! "assert N IN { 16 , 32 , 64 } ;")
  expect 4 (tokens! "assert op != 0.0 ;")
  expect 4 (tokens! "assert rounding != FPRounding_TIEAWAY ;")
  expect 4 (tokens! "bits ( N ) result ;")
  expect 4 (tokens! "if N == 16 then")
  skipUntaken 4
  expect 4 (tokens! "elsif N == 32 && isbfloat then")
  skipUntaken 4
  expect 4 (tokens! "elsif N == 32 then")
  skipUntaken 4
  expect 4 (tokens! "else")
  let [minExp,e,f] ← takeRow 8 (tokens! "minimum_exp = - ? ; E = ? ; F = ? ;") | failure
  expect 4 (tokens! "if op < 0.0 then")
  let neg ← bit (← one 8 (tokens! "sign = ? ; mantissa = - op ;"))
  expect 4 (tokens! "else")
  let pos ← bit (← one 8 (tokens! "sign = ? ; mantissa = op ;"))
  let initial ← nat (← one 4 (tokens! "exponent = ? ;"))
  let up ← readBody
  let down ← readBody
  return ⟨← nat minExp,← nat e,← nat f,neg,pos,initial,up,down⟩

def parse (rows : List Row) : Option Program := (prefixParser.run rows).map Prod.fst
def expected : Program := ⟨1022,11,52,true,false,0,⟨.lt,1,.mul,2,.sub,1⟩,⟨.ge,2,.div,2,.add,1⟩⟩
set_option maxRecDepth 65536
set_option cbv.maxSteps 3000000
theorem source_parses : parse rowsFPRound = some expected := by cbv
def program := (parse rowsFPRound).get (by rw [source_parses]; rfl)
theorem program_eq : program=expected := by simp [program,source_parses]

def Body.guard (b : Body) (m : ℚ) : Prop :=
  match b.test with | .lt => m < b.bound | .ge => b.bound ≤ m
def Body.nextM (b : Body) (m : ℚ) : ℚ :=
  match b.scale with | .mul => m*b.factor | .div => m/b.factor
def Body.nextE (b : Body) (e : ℤ) : ℤ :=
  match b.adjust with | .sub => e-b.delta | .add => e+b.delta

inductive Executes (b : Body) : ℚ → ℤ → ℚ → ℤ → Prop
  | stop {m e} : ¬ b.guard m → Executes b m e m e
  | again {m e r f} : b.guard m → Executes b (b.nextM m) (b.nextE e) r f → Executes b m e r f

theorem first_iff (m e r f) : Executes expected.first m e r f ↔ Raise m e r f := by
  constructor
  · intro h
    induction h with
    | stop g => exact .stop (le_of_not_gt g)
    | again g _ ih => exact .again g ih
  · intro h
    induction h with
    | stop g => exact .stop (not_lt_of_ge g)
    | again g _ ih => exact .again g ih

theorem second_iff (m e r f) : Executes expected.second m e r f ↔ Lower m e r f := by
  constructor
  · intro h
    induction h with
    | stop g => exact .stop (lt_of_not_ge g)
    | again g _ ih => exact .again g ih
  · intro h
    induction h with
    | stop g => exact .stop (not_le_of_gt g)
    | again g _ ih => exact .again g ih

def Runs (m mant : ℚ) (exp : ℤ) : Prop :=
  ∃ a b, Executes program.first m program.initial a b ∧ Executes program.second a b mant exp

theorem normalization_spec {m mant : ℚ} {exp : ℤ} (h : Runs m mant exp) :
    exp = exponent m ∧ mant = m / pow2 exp := by
  obtain ⟨a,b,up,down⟩ := h
  rw [program_eq] at up down
  exact normalization_unique ((first_iff ..).1 up) ((second_iff ..).1 down)

theorem normalization_total (m : ℚ) (hm : 0<m) :
    Runs m (m / pow2 (exponent m)) (exponent m) := by
  obtain ⟨a,b,r,f,up,down⟩ := normalization_terminates m hm
  obtain ⟨e,mant⟩ := normalization_unique up down
  subst f r
  refine ⟨a,b,?_,?_⟩ <;> rw [program_eq]
  exact (first_iff ..).2 up
  exact (second_iff ..).2 down

/-- An executable normalized pair, certified by the operational semantics of both
source loops. Its exact exponent and actual mantissa are consumed by rounding. -/
def normalized (m : ℚ) (h : 0<m) : {v : ℚ × ℤ // Runs m v.1 v.2} :=
  ⟨(m / pow2 (exponent m),exponent m),normalization_total m h⟩

end SemanticFP.NormalizeSource
