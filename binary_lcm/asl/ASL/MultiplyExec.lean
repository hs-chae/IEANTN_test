/-
Copyright (c) 2026 the IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import ASL.MultiplyMath
import ASL.MultiplySource
import ASL.DecodeLocals
import ASL.PlatformRegisters

namespace BinaryLCM.ASL.Multiply
open Reference Offside

structure Params where
  d : Register
  n : Register
  m : Register
  a : Option Register
  size : Option Nat
  destsize : Option Nat
  unsigned : Option Bool
  subtract : Option Bool
  deriving DecidableEq

private def num (env : Local.Env) (name : String) : Option Nat := do
  let .num n ← env.lookup name | none
  return n
private def flag (env : Local.Env) (name : String) : Option Bool := do
  let .flag f ← env.lookup name | none
  return f
private def reg (env : Local.Env) (name : String) : Option Register := do
  let i ← num env name
  guard (i < 32)
  return BitVec.ofNat 5 i

def params (env : Local.Env) : Option Params := do
  return ⟨← reg env "d", ← reg env "n", ← reg env "m", reg env "a", num env "datasize",
    num env "destsize", flag env "unsigned", flag env "sub_op"⟩

def Params.register (p : Params) : String → Option Register
  | "n" => some p.n | "m" => some p.m | "a" => p.a | "d" => some p.d | _ => none

def Params.width (p : Params) : String → Option Nat
  | "datasize" => p.size | "destsize" => p.destsize | _ => none

structure Frame where
  state : State
  words : List (String × BitVec 64) := []
  result : Option Int := none

/-- Each primitive call is an explicit parameter of the statement rules. -/
@[ext] structure ArithmeticLibrary where
  uint : BitVec 64 → Int
  intOf : Bool → BitVec 64 → Int
  zero : BitVec 64 → Bool
  divide : Int → Int → Option Int
  readX : State → Register → Option (BitVec 64)
  writeX : State → Register → BitVec 64 → Option State

def fastLibrary : ArithmeticLibrary := ⟨fun w => w.toNat, integer, fun w => w == 0#64, ratio,
  fun s r => some (s.readX r), fun s r w => some (s.writeX r w)⟩

private theorem uint_exists (x : BitVec 64) : ∃ v, IntegerReader.Evaluates Inputs.uint .uint x v :=
  ⟨_, (IntegerReader.official_uint x _).mpr rfl⟩
private theorem int_exists (u : Bool) (x : BitVec 64) : ∃ v, IntCall u x v :=
  ⟨_, (intCall_iff u x _).mpr rfl⟩
private def zeroFill : Bool :=
  (Carry.parseZero Inputs.isZero Inputs.zeros Inputs.replicate).get (by rw [Carry.zero_source]; rfl)

private theorem zeroFill_eq : zeroFill = false := by simp [zeroFill, Carry.zero_source]

/-- Select the uniquely proved results of the actual source readers and zero-test;
`referenceRatio` follows the source conditionals with mathematical real operands. -/
noncomputable def sourceLibrary : ArithmeticLibrary where
  uint w := (uint_exists w).choose
  intOf u w := (int_exists u w).choose
  zero w := w == Carry.repeatBit zeroFill 64
  divide := referenceRatio
  readX s r := Platform.readRegister s r 64
  writeX s r w := Platform.writeRegister s r 64 w

theorem library_correct : sourceLibrary = fastLibrary := by
  apply ArithmeticLibrary.ext
  · funext w; exact (IntegerReader.official_uint w _).mp (uint_exists w).choose_spec
  · funext u w; exact (intCall_iff u w _).mp (int_exists u w).choose_spec
  · funext w
    change (w == Carry.repeatBit zeroFill 64) = (w == 0#64)
    rw [zeroFill_eq, Carry.repeat_false]
  · exact referenceRatio_eq
  · funext s r; exact Platform.readRegister64_eq s r
  · funext s r w; exact Platform.writeRegister64_eq s r w

private def test (lib : ArithmeticLibrary) (p : Params) : Tokens → Frame → Option Bool
  | ["IsZero","(",w,")"], st => return lib.zero (← st.words.lookup w)
  | ["sub_op"], _ => p.subtract
  | _, _ => none

/-- Integer expressions appearing on the RHS of the `result` assignment. Only the
selected binary operators, calls, punctuation and operand scope are accepted. -/
private def rhs (lib : ArithmeticLibrary) (p : Params) (s : Frame) : Tokens → Option Int
  | ["0"] => some 0
  | ["Int","(",x,",","unsigned",")","*","Int","(",y,",","unsigned",")"] => do
    let u ← p.unsigned
    return lib.intOf u (← s.words.lookup x) * lib.intOf u (← s.words.lookup y)
  | ["UInt","(",a,")",op,"(","UInt","(",x,")","*","UInt","(",y,")",")"] => do
    let z := lib.uint (← s.words.lookup a)
    let product := lib.uint (← s.words.lookup x) * lib.uint (← s.words.lookup y)
    match op with | "+" => some (z + product) | "-" => some (z - product) | _ => none
  | ["RoundTowardsZero","(","Real","(","Int","(",x,",","unsigned",")",")","/",
     "Real","(","Int","(",y,",","unsigned",")",")",")"] => do
    let u ← p.unsigned
    lib.divide (lib.intOf u (← s.words.lookup x)) (lib.intOf u (← s.words.lookup y))
  | _ => none

/-- Positive-width integer slices. The high-half case first takes the low 128 bits, then
extracts 127:64; this also handles negative integers by their two's-complement low bits. -/
private def slice (p : Params) (i : Int) : Tokens → Option (BitVec 64)
  | [w,"-","1",":","0"] => do guard ((← p.width w) == 64); return BitVec.ofInt 64 i
  | ["127",":","64"] => some ((BitVec.ofInt 128 i).extractLsb' 64 64)
  | _ => none

private def atom (lib : ArithmeticLibrary) (p : Params) (ts : Tokens) (s : Frame) : Option (Exit Frame Unit) := do
  match ts with
  | ["bits","(",sz,")",name,"=","X","[",r,"]"] =>
    guard ((← p.width sz) == 64)
    let value ← lib.readX s.state (← p.register r)
    return .next { s with words := (name,value)::s.words }
  | ["integer","result"] => return .next { s with result := none }
  | "result" :: "=" :: e => return .next { s with result := some (← rhs lib p s e) }
  | "X" :: "[" :: r :: "]" :: "=" :: "result" :: "<" :: rest =>
    guard (rest.getLast? == some ">")
    let w ← slice p (← s.result) rest.dropLast
    return .next { s with state := ← lib.writeX s.state (← p.register r) w }
  | _ => none

def serviceWith (lib : ArithmeticLibrary) (p : Params) : Service Frame Unit :=
  ⟨test lib p, fun _ _ _ => none, atom lib p⟩

def service := serviceWith fastLibrary

def runCode (code : Code) (p : Params) (s : State) : Option State := do
  let .next last ← code.run (service p) ⟨s,[],none⟩ | none
  return last.state.advance

def exec (d : Decoded) (env : Local.Env) (s : State) : Option State := do
  runCode (← cached d.file) (← params env) s

/-- The complete XML operation interpreted with relational statement semantics. -/
def SourceStep (d : Decoded) (env : Local.Env) (s t : State) : Prop :=
  ∃ text code p last, sourceText d.file = some text ∧ Offside.program text = some code ∧
    params env = some p ∧ Evaluates (serviceWith sourceLibrary p) code ⟨s,[],none⟩ (.next last) ∧ t = last.state.advance

theorem exec_iff (d : Decoded) (env : Local.Env) (s t : State) : exec d env s = some t ↔ SourceStep d env s t := by
  unfold exec SourceStep
  rw [library_correct, ← cached_correct]
  change _ ↔ ∃ text code p last, _ ∧ _ ∧ _ ∧ Evaluates (service p) code ⟨s,[],none⟩ (.next last) ∧ t = last.state.advance
  cases ht : sourceText d.file with
  | none => simp
  | some text =>
    cases hp : Offside.program text with
    | none => simp [hp]
    | some code =>
      cases hq : params env with
      | none => simp [hp]
      | some p =>
        cases h : code.run (service p) ⟨s,[],none⟩ with
        | none => simp [hp, runCode, ← run_iff, h]
        | some out => cases out <;> simp [hp, runCode, ← run_iff, h, eq_comm]

private theorem sub_cast (a b : Int) : BitVec.ofInt 64 (a-b) = BitVec.ofInt 64 a - BitVec.ofInt 64 b := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

private theorem extractHigh (v : BitVec 128) : v.extractLsb' 64 64 = (v >>> 64).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rfl

/-- Complete 64-bit UMULH Execute, for arbitrary register values and addresses. -/
theorem wide_run (p : Params) (s : State) (sz : p.size = some 64) (u : p.unsigned = some true) :
    runCode wideCode p s = some ((s.writeX p.d
      ((((s.readX p.n).zeroExtend 128 * (s.readX p.m).zeroExtend 128) >>> 64).truncate 64)).advance) := by
  simp +decide [List.lookup, runCode, wideCode, Code.run, service, serviceWith, fastLibrary, atom, rhs, slice, Params.width, Params.register,
    sz, u, guard, integer, BitVec.ofInt_mul, extractHigh]

/-- Complete 64-bit MADD and MSUB Execute including both branches of the operation. -/
theorem accum_run (p : Params) (s : State) (ra : Register) (sub : Bool)
    (sz : p.size = some 64) (dz : p.destsize = some 64) (ha : p.a = some ra) (hs : p.subtract = some sub) :
    runCode accumCode p s = some ((s.writeX p.d (if sub then s.readX ra - s.readX p.n * s.readX p.m
      else s.readX ra + s.readX p.n * s.readX p.m)).advance) := by
  cases sub <;> simp +decide [List.lookup, runCode, accumCode, Code.run, service, serviceWith, fastLibrary, test, atom, rhs, slice,
    Params.width, Params.register, sz, dz, ha, hs, guard, sub_cast, BitVec.ofInt_add, BitVec.ofInt_mul]

/-- Complete unsigned 64-bit UDIV, including division by a zero register. -/
theorem divide_run (p : Params) (s : State) (sz : p.size = some 64) (u : p.unsigned = some true) :
    runCode divideCode p s = some ((s.writeX p.d (if s.readX p.m == 0#64 then 0#64
      else s.readX p.n / s.readX p.m)).advance) := by
  by_cases h : s.readX p.m = 0#64
  · simp +decide [List.lookup, runCode, divideCode, Code.run, service, serviceWith, fastLibrary, test, atom, rhs, slice,
      Params.width, Params.register, sz, u, h, guard]
  · have hn : (s.readX p.m).toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq hz)
    have hdiv : BitVec.ofNat 64 ((s.readX p.n).toNat / (s.readX p.m).toNat) = s.readX p.n / s.readX p.m := by
      rw [← BitVec.toNat_udiv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp +decide [List.lookup, runCode, divideCode, Code.run, service, serviceWith, fastLibrary, test, atom, rhs, slice,
      Params.width, Params.register, sz, u, h, hn, guard, integer]
    rw [Int.ofNat_ediv_ofNat, BitVec.ofInt_natCast, hdiv]

end BinaryLCM.ASL.Multiply
