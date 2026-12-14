import AslClosure.CallDispatch
import ASLLang.ArithmeticMultiply
import LCMClosure.RoundingInput

namespace LCMClosure.LegacyRounding
open BinaryLCM.ASL BinaryLCM.LanguageReference.Arithmetic
open AslClosure.Legacy
set_option maxRecDepth 48000
set_option maxHeartbeats 16000000

inductive Last | oneMinus | minusOne | onePlus deriving BEq, DecidableEq
structure Rule where
  nonnegative : Bool
  last : Last
  deriving DecidableEq

private def parseLast (s : List String) : Option Last :=
  if s == SExpr.tokens "Z.sub Z.one (Q.to_bigint x)" then some .oneMinus
  else if s == SExpr.tokens "Z.sub (Q.to_bigint x) Z.one" then some .minusOne
  else if s == SExpr.tokens "Z.add Z.one (Q.to_bigint x)" then some .onePlus
  else none

/-- Parse both function bodies, including the operand order, and check the first matching dispatcher clause. -/
def readRule (helper key : String) (prelude body : List String) : Option Rule := do
  let names ← primitiveNames
  guard (usesBody helper && names.contains key)
  let clause ← Input.clauses.find? (·.key == key)
  guard (SExpr.tokens clause.raw == SExpr.tokens
    ("| (\"" ++ key ++ "\", [ ], [VReal x ]) -> Some (VInt (prim_" ++ key ++ " x))"))
  guard (prelude.map SExpr.tokens == (["__builtin integer " ++ key ++ "(real x);",
    "integer " ++ helper ++ "(real x)", "return " ++ key ++ "(x);"] : List String).map SExpr.tokens)
  let [header, cond, t, den, exactInt, otherwise, op, closing] := body.map SExpr.tokens | none
  guard (header == SExpr.tokens ("let prim_" ++ key ++ " (x: real): bigint =") &&
    t == SExpr.tokens "Q.to_bigint x" && exactInt == t &&
    den == SExpr.tokens "end else if Z.equal Z.one (Q.den x) then begin (* exact int *)" &&
    otherwise == SExpr.tokens "end else begin" && closing == ["end"])
  let ng ← if cond == SExpr.tokens "if Q.sign x >= 0 then begin" then some true else
    if cond == SExpr.tokens "if Q.sign x <= 0 then begin" then some false else none
  return ⟨ng, ← parseLast op⟩

def downRule := readRule "RoundDown" "round_down_real" RoundingInput.downBuiltin RoundingInput.down
def upRule := readRule "RoundUp" "round_up_real" RoundingInput.upBuiltin RoundingInput.up

theorem down_source : downRule = some ⟨true,.oneMinus⟩ := by decide +kernel
theorem up_source : upRule = some ⟨false,.onePlus⟩ := by decide +kernel

def trunc (q : ℚ) : Int := q.num.tdiv q.den

def Rule.run (r : Rule) (q : ℚ) : Int :=
  if (if r.nonnegative then 0 ≤ q else q ≤ 0) then trunc q else
  if q.den = 1 then trunc q else
  match r.last with
  | .oneMinus => 1 - trunc q
  | .minusOne => trunc q - 1
  | .onePlus => 1 + trunc q

theorem trunc_nonneg (q : ℚ) (hq : 0 ≤ q) : trunc q = ⌊q⌋ :=
  (Int.tdiv_eq_ediv_of_nonneg (Rat.num_nonneg.mpr hq)).trans Rat.floor_def'.symm

theorem trunc_nonpos (q : ℚ) (hq : q ≤ 0) : trunc q = ⌈q⌉ := by
  have hn : 0 ≤ -q.num := neg_nonneg.mpr (Rat.num_nonpos.mpr hq)
  rw [Rat.ceil_def', ← Int.tdiv_eq_ediv_of_nonneg hn, Int.neg_tdiv, neg_neg]
  rfl

private theorem noninteger (q : ℚ) (h : q.den ≠ 1) : ⌈q⌉ = ⌊q⌋ + 1 := by
  apply (Int.ceil_eq_floor_add_one_iff_notMem q).mpr
  rintro ⟨z, rfl⟩
  exact h (Rat.den_intCast z)

private theorem integral (q : ℚ) (h : q.den = 1) : ⌈q⌉ = ⌊q⌋ := by
  rw [← (Rat.den_eq_one_iff q).mp h, Int.ceil_intCast, Int.floor_intCast]

def down (q : ℚ) := downRule.map (·.run q)
def up (q : ℚ) := upRule.map (·.run q)

theorem down_negative_fraction (q : ℚ) (h : q < 0) (d : q.den ≠ 1) :
    down q = some (-⌊q⌋) := by
  simp only [down,down_source,Option.map_some,Rule.run,↓reduceIte,not_le.mpr h,d,if_false]
  rw [trunc_nonpos q h.le, noninteger q d]
  congr 1 <;> omega

theorem down_exact_domain (q : ℚ) : down q = some ⌊q⌋ ↔ 0 ≤ q ∨ q.den = 1 := by
  by_cases h : 0 ≤ q
  · simp [down,down_source,Rule.run,h,trunc_nonneg q h]
  by_cases d : q.den = 1
  · simp [down,down_source,Rule.run,h,d,trunc_nonpos q (le_of_not_ge h),integral q d]
  have neg := lt_of_not_ge h
  rw [down_negative_fraction q neg d]
  have hf := Int.floor_lt_zero.mpr neg
  simp only [h,d,or_self,Option.some.injEq,iff_false]
  omega

theorem up_all (q : ℚ) : up q = some ⌈q⌉ := by
  by_cases h : q ≤ 0
  · simp [up,up_source,Rule.run,h,trunc_nonpos q h]
  have pos := (lt_of_not_ge h).le
  by_cases d : q.den = 1
  · simp [up,up_source,Rule.run,h,d,trunc_nonneg q pos,integral q d]
  · simp [up,up_source,Rule.run,h,d,trunc_nonneg q pos,noninteger q d,add_comm]

def historical (dir : Multiply.Direction) (q : ℚ) : Option Int :=
  match dir with | .down => down q | .up => up q

/-- Execute the library calls selected by the original Arm XML helper. -/
def towardsZero (q : ℚ) : Option Int := do
  let (pos,neg) ← Multiply.roundCalls
  if q = 0 then return 0
  historical (if 0 ≤ q then pos else neg) q

theorem guarded (q : ℚ) :
    towardsZero q = some (if q = 0 then 0 else if 0 ≤ q then ⌊q⌋ else ⌈q⌉) := by
  simp only [towardsZero,Multiply.round_source,Option.bind_some]
  by_cases z : q = 0
  · simp [z]
  by_cases h : 0 ≤ q
  · simpa [z,h,historical] using (down_exact_domain q).2 (Or.inl h)
  · simpa [z,h,historical] using up_all q

def quotient (a b : Int) : Option Int :=
  if b = 0 then none else towardsZero ((a : ℚ) / (b : ℚ))

theorem quotient_eq : quotient = referenceQuotient := by
  rw [referenceQuotient_eq,Multiply.referenceRatio_eq]
  funext a b
  by_cases h : b = 0 <;> simp [quotient,Multiply.ratio,h,guarded]

def library : Multiply.ArithmeticLibrary := { multiplyLibrary with divide := quotient }

theorem library_eq : library = Multiply.sourceLibrary := by
  rw [← multiplyLibrary_eq]
  unfold library
  rw [quotient_eq]
  rfl

end LCMClosure.LegacyRounding
