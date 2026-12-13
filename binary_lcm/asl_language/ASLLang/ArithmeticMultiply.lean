import ASLLang.Arithmetic
import ASL.MultiplyExec

set_option maxRecDepth 64000
set_option maxHeartbeats 2000000

namespace BinaryLCM.LanguageReference.Arithmetic
open BinaryLCM.ASL

private def evalRound (direction : Rounding) (q : ℚ) : Int :=
  match direction with
  | .floor => ⌊q⌋ | .ceil => ⌈q⌉
  | .truncate => if 0 ≤ q then ⌊q⌋ else ⌈q⌉

private def direction (r : Rules) : Multiply.Direction → Rounding
  | .down => r.roundDown | .up => r.roundUp

/-- Interpret the positive and negative branches of the original RoundTowardsZero helper.
    The independently imported ACL2 Real, guarded RDIV, FLOOR and CEILING cases act on
    exact rationals. A failing divisor check has no normal result. -/
def referenceQuotient (a b : Int) : Option Int := do
  let (pos,neg) ← Multiply.roundCalls
  let r := actualRules
  let law := r.divide
  if law.guardArg.val a b = 0 then none else
    let q := ((law.numerator.val a b : Int) : ℚ) / (law.denominator.val a b : Int)
    some (if q = 0 then 0 else if 0 ≤ q then evalRound (direction r pos) q
          else evalRound (direction r neg) q)

theorem referenceQuotient_eq : referenceQuotient = Multiply.referenceRatio := by
  rw [Multiply.referenceRatio_eq]
  funext a b
  simp only [referenceQuotient,actualRules_eq,Multiply.round_source]
  rfl

theorem quotient_complete (a b v : Int) : referenceQuotient a b = some v ↔ Multiply.RealRatio a b v := by
  rw [referenceQuotient_eq,Multiply.referenceRatio_iff]

private def intSelect (unsigned : Bool) (w : BitVec 64) : Int :=
  if unsigned then readUInt w else readSInt w

private def zeroWord (w : BitVec 64) : Bool := actualRules.equalBits.eval (w.toNat : Int) 0

def multiplyLibrary : Multiply.ArithmeticLibrary where
  uint := readUInt
  intOf := intSelect
  zero := zeroWord
  divide := referenceQuotient
  readX s r := Platform.readRegister s r 64
  writeX s r w := Platform.writeRegister s r 64 w

theorem multiplyLibrary_eq : multiplyLibrary = Multiply.sourceLibrary := by
  apply Multiply.ArithmeticLibrary.ext
  · funext w
    exact (readUInt_eq w).trans (congrFun (congrArg Multiply.ArithmeticLibrary.uint
      Multiply.library_correct.symm) w)
  · funext u w
    have h := congrFun (congrFun (congrArg Multiply.ArithmeticLibrary.intOf Multiply.library_correct.symm) u) w
    change intSelect u w = _
    rw [← h]
    cases u <;> simp [intSelect,readUInt_eq,readSInt_eq,Multiply.fastLibrary,Multiply.integer]
  · funext w
    have h := congrFun (congrArg Multiply.ArithmeticLibrary.zero Multiply.library_correct.symm) w
    change zeroWord w = _
    rw [← h]
    change actualRules.equalBits.eval (w.toNat : Int) 0 = (w == 0)
    exact equalBits_zero w
  · exact referenceQuotient_eq
  · rfl
  · rfl

inductive NumStmt
  | product (x y : String)
  | accumulate (base op x y : String)

def NumStmt.tokens : NumStmt → List String
  | .product x y => ["result","=","Int","(",x,",","unsigned",")","*","Int","(",y,",","unsigned",")"]
  | .accumulate z op x y => ["result","=","UInt","(",z,")",op,"(","UInt","(",x,")","*","UInt","(",y,")",")"]

def numStmt : (ts : List String) → Option { n : NumStmt // ts = n.tokens }
  | ["result","=","Int","(",x,",","unsigned",")","*","Int","(",y,",","unsigned",")"] =>
    some ⟨.product x y,rfl⟩
  | ["result","=","UInt","(",z,")",op,"(","UInt","(",x,")","*","UInt","(",y,")",")"] =>
    some ⟨.accumulate z op x y,rfl⟩
  | _ => none

private def arith (op : ArithLaw) (a b : Int) : Int :=
  if actualRules.binLeft then op.eval a b else op.eval b a

private theorem times_exact (a b : Int) : arith actualRules.times a b = a*b := by
  simp only [arith,actualRules_eq]
  rfl

private theorem minus_exact (a b : Int) : arith actualRules.minus a b = a-b := by
  simp only [arith,actualRules_eq]
  rfl

private def numerical (lib : Multiply.ArithmeticLibrary) (p : Multiply.Params)
    (f : Multiply.Frame) : NumStmt → Option Int
  | .product x y => do
    let u ← p.unsigned
    return arith actualRules.times (lib.intOf u (← f.words.lookup x)) (lib.intOf u (← f.words.lookup y))
  | .accumulate a op x y => do
    let z := lib.uint (← f.words.lookup a)
    let prod := arith actualRules.times (lib.uint (← f.words.lookup x)) (lib.uint (← f.words.lookup y))
    match op with
    | "+" => some (plus actualRules z prod)
    | "-" => some (arith actualRules.minus z prod)
    | _ => none

private def setResult (f : Multiply.Frame) (x : Option Int) : Option (Offside.Exit Multiply.Frame Unit) := do
  return .next { f with result := some (← x) }

/-- Original complete Multiply/Divide statement texts dispatch numeric assignments
    to the reference operators. Other atoms, including architectural register effects,
    use the existing source interpreter with the new numeric library. -/
def multiplyService (p : Multiply.Params) : Offside.Service Multiply.Frame Unit :=
  let lib := multiplyLibrary
  let prior := Multiply.serviceWith lib p
  { prior with atom := fun ts f => match numStmt ts with
      | some ⟨op,_⟩ => setResult f (numerical lib p f op)
      | none => prior.atom ts f }

private theorem numerical_eq (lib : Multiply.ArithmeticLibrary) (p : Multiply.Params)
    (f : Multiply.Frame) (op : NumStmt) :
    setResult f (numerical lib p f op) = (Multiply.serviceWith lib p).atom op.tokens f := by
  cases op with
  | product x y =>
    simp only [numerical,times_exact]
    rfl
  | accumulate a op x y =>
    simp only [numerical,times_exact,plus_exact,minus_exact]
    rfl

private theorem service_ext {a b : Offside.Service σ ρ} (hc : a.condition = b.condition)
    (hm : a.matches = b.matches) (ha : a.atom = b.atom) : a = b := by
  cases a
  cases b
  simp_all

theorem multiply_equal (p : Multiply.Params) :
    multiplyService p = Multiply.serviceWith Multiply.sourceLibrary p := by
  rw [← multiplyLibrary_eq]
  apply service_ext (a := multiplyService p) (b := Multiply.serviceWith multiplyLibrary p) rfl rfl
  funext ts f
  simp only [multiplyService]
  cases h : numStmt ts with
  | none => rfl
  | some pair =>
    obtain ⟨op,ho⟩ := pair
    exact ho ▸ numerical_eq multiplyLibrary p f op

#print axioms multiply_equal
end BinaryLCM.LanguageReference.Arithmetic
