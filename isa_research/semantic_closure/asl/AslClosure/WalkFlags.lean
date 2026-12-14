import AslClosure.FlagInputs
import AslClosure.StageSyntax
import AslClosure.DescriptorUpdate

namespace AslClosure.Ports.Stage.WalkFlags
open BinaryLCM.ASL Offside
set_option maxRecDepth 60000
set_option maxHeartbeats 16000000

/-- Every mention of the entire local result must be its declaration or its
return. References to the entire nested descriptor-update record are rejected. -/
private def flagsUse (row : Lexer.Line) : Bool :=
  row.2.any fun token => token == "result" || token == "result.descupdate" ||
    token.startsWith "result.descupdate."

open Lean Meta Elab Command in
run_cmd do
  let some value := (← getConstInfo ``SharedDocument.raw0).value? true | throwError "archived XML missing"
  let .lit (.strVal raw) := value | throwError "expected archived XML literal"
  let data := raw.toUTF8
  let check := fun (span : Nat × Nat) (fragment : String) => do
    unless data.extract span.1 span.2 == fragment.toUTF8 do throwError "raw fragment mismatch at {span.1}"
    let some t := Syntax.archiveCharacters fragment | throwError "undecoded source XML at {span.1}"
    pure t
  let walk ← check FlagInputs.walkSpan FlagInputs.walkRaw
  for (span,fragment,rows) in [(FlagInputs.flagsSpan,FlagInputs.flagsRaw,FlagInputs.flags),
      (FlagInputs.recordSpan,FlagInputs.recordRaw,FlagInputs.record)] do
    unless (← check span fragment) == String.intercalate "\n" rows do throwError "record definition differs"
  let rows := walk.splitOn "\n"
  let tokens := rows.flatMap Lexer.lines
  unless (tokens.filter flagsUse).filter (fun r => r.2 != ["return","result",";"]) ==
      [(4,["TLBRecord","result",";"]),(12,["result.descupdate.AF","=","TRUE",";"]),
       (12,["result.descupdate.AP","=","TRUE",";"]),(12,["result.descupdate.AP","=","TRUE",";"]),
       (4,["result.descupdate.descaddr","=","descaddr",";"])] do
    throwError "unexpected read, write, alias, or initializer of the local update fields in the complete walker"
  let start := rows.findIdx (fun l => l.trimAscii.toString == "if desc<10> == '0' then")
  let stop := rows.findIdx (fun l => l.trimAscii.toString == "result.descupdate.descaddr = descaddr;")
  unless (rows.drop start).take (stop+1-start) == FlagInputs.updates do throwError "walk update code differs"

structure Fields where
  af : Option Bool := none
  ap : Option Bool := none
  deriving DecidableEq

private def fields (src : List String) :=
  (src.flatMap Lexer.lines).filterMap fun line => match line.2 with
    | [ty,name,","] => some (ty,name)
    | _ => none

def historical : Option Fields := do
  guard ((fields FlagInputs.record).contains ("DescriptorUpdate","descupdate") &&
    (fields FlagInputs.flags).contains ("boolean","AF") && (fields FlagInputs.flags).contains ("boolean","AP"))
  guard (FlagInputs.declaration == ["| Stmt_VarDeclsNoInit(ty, vs, loc) ->",
    "List.iter (fun v -> Env.addLocalVar loc env v (mk_uninitialized loc env ty)) vs"] &&
    FlagInputs.localRecord == ["and mk_uninitialized (loc: l) (env: Env.t) (x: AST.ty): value =",
      "( match x with","| Type_Constructor(tc) ->","(match Env.getRecord env tc with","| Some fs ->",
      "mkrecord (List.map (fun (ty, f) -> (f, mk_uninitialized loc env ty)) fs)","| None ->",
      "(match Env.getTypedef env tc with","| Some ty' -> mk_uninitialized loc env ty'",
      "| None     -> VUninitialized",")",")"])
  return ⟨none,none⟩

theorem local_unset : historical = some ⟨none,none⟩ := by decide +kernel

def path : Option Code := Platform.Configuration.body
  ((0,["WalkFlags","(",")"]) :: (FlagInputs.updates.flatMap Lexer.lines)) "WalkFlags()"
private def cached := asl_checked_code% path
theorem parsed : path = some cached := by rfl

private def svc (accessFlag dirtyUpdate desc51 : Bool) : Service Fields Unit where
  condition ts _ := match ts with
    | ["desc","<","10",">","=","=","'0'"] => some (!accessFlag)
    | ["update_AP","&","&","desc","<","51",">","=","=","'1'"] => some (dirtyUpdate && desc51)
    | _ => none
  «matches» _ _ _ := none
  atom ts f := match ts with
    | ["result.descupdate.descaddr","=","descaddr"] => some (.next f)
    | _ => none

def leaf (accessFlag dirtyUpdate desc51 : Bool) (start : Fields) : Option Fields := do
  let code ← path
  let .next out ← code.run (svc accessFlag dirtyUpdate desc51) start | none
  return out

/-- A leaf whose AF is already set and whose hardware dirty update is disabled
does not assign either local flag. This holds for any incoming field values. -/
theorem preserved (s : Fields) (desc51 : Bool) : leaf true false desc51 s = some s := by
  rw [leaf,parsed]
  rfl

def guardValue (field : Option Bool) : Option Bool := do
  guard (FlagInputs.booleanGuard == ["let to_bool (loc: AST.l) (x: value): bool =",
    "(match x with","| VBool b -> b","| _ -> raise (EvalError (loc, \"boolean expected\"))",")"] &&
    FlagInputs.branch.contains "if to_bool loc (eval_expr loc env c) then" &&
    FlagInputs.branch.contains "eval (S_Elsif_Cond(c, t) :: els) e")
  field

theorem guard_observation (f : Option Bool) : guardValue f = f := by rfl

/-- Compose the uninitialized local, the original successful leaf's complete
flag-assignment region, and the original CheckAndUpdateDescriptor body. -/
def historicalCheck (desc51 : Bool) (fault : ρ) (faulted : Bool) (s : σ) (rest : Service (Update.Frame σ) ρ) :=
  do
    let start ← historical
    let requests ← leaf true false desc51 start
    Update.runFields fault faulted (guardValue requests.af) (guardValue requests.ap) s rest

theorem historical_check_fails (desc51 : Bool) (fault : ρ) (faulted : Bool) (s : σ)
    (rest : Service (Update.Frame σ) ρ) : historicalCheck desc51 fault faulted s rest = none := by
  rw [historicalCheck,local_unset]
  simp only [Option.bind_eq_bind,Option.bind_some,preserved,guard_observation,Update.missing_af]

end AslClosure.Ports.Stage.WalkFlags
