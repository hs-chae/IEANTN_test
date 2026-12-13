import ASLLang.ArithmeticDispatchInputs
import ASLLang.ArithmeticReader

namespace BinaryLCM.LanguageReference.Arithmetic

/-- The historical interpreter tries the primitive table first. We follow the successful
    arm, whose only other action when tracing is enabled is printing the invocation.
    The fallback to an ASL body is unreachable after successful primitive dispatch. -/
private def primitiveFirst : Bool := Id.run do
  let src := Input.evalCall.map SExpr.tokens
  let expected := [
    "and eval_call (loc: l) (env: Env.t) (f: ident) (tvs: value list) (vs: value list): unit =",
    "(match eval_prim (name_of_FIdent f) tvs vs with", "| Some r ->",
    "if !trace_primop then begin", "Printf.printf \"TRACE primop: %s \" (pprint_ident f);",
    "List.iter (fun v -> Printf.printf \" [%s]\" (pp_value v)) tvs;",
    "List.iter (fun v -> Printf.printf \" %s\" (pp_value v)) vs;",
    "Printf.printf \" --> %s\\n\" (pp_value r);", "end;", "raise (Return (Some r))", "| None ->"]
  return src.take expected.length == expected.map SExpr.tokens

private def otherClause (tokens : List String) : Bool :=
  match tokens with
  | "|" :: discriminator :: _ => discriminator.startsWith "(\"" && discriminator.endsWith "\"," &&
                                  discriminator != "(\"pow_int_int\","
  | _ => false

/-- Complete dispatch prefix through the first matching primitive name, including the
    two typed integer inputs and the binding of each argument in the returned value. -/
private def selectedPower : Bool := Id.run do
  let h :: scrut :: rows := Input.evalPrefix.map SExpr.tokens | return false
  let row :: skipped := rows.reverse | return false
  return h == SExpr.tokens "let eval_prim (f: string) (tvs: value list) (vs: value list): value option =" &&
    scrut == SExpr.tokens "( match (f, tvs, vs) with" && skipped.all otherClause &&
    row == SExpr.tokens "| (\"pow_int_int\", [ ], [VInt x; VInt y ]) -> Some (VInt (prim_pow_int_int x y))"

inductive ExecutablePower | pow deriving BEq, DecidableEq

/-- Mathematical projection of the successful Z.to_int/assert/Z.pow path.
    The original OCaml conversion requires an exponent representable by its machine int. -/
def parseExecutablePower : Option ExecutablePower := do
  guard (primitiveFirst && selectedPower)
  guard (Input.directPower.map SExpr.tokens == [
    "let prim_pow_int_int (x: bigint) (y: bigint): bigint =", "let y' = Z.to_int y in",
    "assert (y' >= 0);", "Z.pow x y'"].map SExpr.tokens)
  return .pow

set_option maxRecDepth 32000 in
theorem direct_power_checked : parseExecutablePower = some .pow := by decide +kernel

def executablePower := parseExecutablePower.get (direct_power_checked ▸ rfl)
theorem executablePower_eq : executablePower = .pow :=
  Option.some.inj ((Option.some_get _).trans direct_power_checked)

def ExecutablePower.eval : ExecutablePower → Nat → Nat → Nat | .pow, b, n => b^n

end BinaryLCM.LanguageReference.Arithmetic
