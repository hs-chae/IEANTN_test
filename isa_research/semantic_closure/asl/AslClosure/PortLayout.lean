import AslClosure.PortInputs
import ASL.Lexer

namespace AslClosure.Ports
open BinaryLCM.ASL
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

inductive Form | any | guest | host deriving BEq, DecidableEq, Repr
structure Layout where
  bank : String
  form : Form
  bits : List (String × Nat)
  deriving BEq, DecidableEq, Repr

private def tag (key raw : String) : Option String := do
  let openTag := "<" ++ key ++ ">"
  let closeTag := "</" ++ key ++ ">"
  guard (raw.startsWith openTag && raw.endsWith closeTag)
  return String.ofList ((raw.toList.drop openTag.length).take (raw.length-openTag.length-closeTag.length))

private def parseField (width : Nat) (s : String) : Option (String × Nat) := do
  let [a,b,c] := (s.toList.splitOn '\n').map (fun l => String.ofList (l.dropWhile (· == ' '))) | none
  let field ← tag "field_name" a
  let hi ← (tag "field_msb" b).bind Lexer.decimal
  let lo ← (tag "field_lsb" c).bind Lexer.decimal
  guard (lo == hi && hi < width)
  return (field,lo)

def parseLayouts (entries : List (String × String × String × List String)) : Option (List Layout) :=
  entries.mapM fun (raw,width,cond,fs) => do
    let bank ← tag "reg_short_name" raw
    let n ← Lexer.decimal width
    guard (n == 64)
    let form ← match cond with
    | "" => some Form.any
    | "When HCR_EL2.E2H != 0b1 or HCR_EL2.TGE != 0b1" => some .guest
    | "When HCR_EL2.E2H == 0b1 and HCR_EL2.TGE == 0b1" => some .host
    | _ => none
    return ⟨bank,form,← fs.mapM (parseField n)⟩

def layout : Option (List Layout) := parseLayouts Input.fields

def layoutTable : List Layout := [
  ⟨"SCTLR_EL1",.any,[("EE",25),("E0E",24),("A",1)]⟩,
  ⟨"SCTLR_EL2",.guest,[("EE",25),("A",1)]⟩,
  ⟨"SCTLR_EL2",.host,[("EE",25),("E0E",24),("A",1)]⟩,
  ⟨"SCTLR_EL3",.any,[("EE",25),("A",1)]⟩]

theorem layout_checked : layout = some layoutTable := by decide +kernel
attribute [irreducible] layout

def fieldBit (ls : List Layout) (bank : String) (host : Bool) (x : BitVec 64) (field : String) : Option Bool := do
  let ls ← ls.find? (fun l => l.bank == bank && (l.form == .any || l.form == (if host then .host else .guest)))
  let off ← ls.bits.lookup field
  return x.getLsbD off

theorem el1_e0e (word : BitVec 64) (host : Bool) :
    fieldBit layoutTable "SCTLR_EL1" host word "E0E" = some (word.getLsbD 24) := by cases host <;> rfl

theorem el2_e0e (word : BitVec 64) (host : Bool) :
    fieldBit layoutTable "SCTLR_EL2" host word "E0E" = if host then some (word.getLsbD 24) else none := by
  cases host <;> rfl

theorem el3_e0e (word : BitVec 64) (host : Bool) :
    fieldBit layoutTable "SCTLR_EL3" host word "E0E" = none := by cases host <;> rfl

end AslClosure.Ports
