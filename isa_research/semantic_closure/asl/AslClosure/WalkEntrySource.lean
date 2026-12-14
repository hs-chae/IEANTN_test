import AslClosure.WalkInputs
import AslClosure.FlagInputs
import AslClosure.StageSyntax

namespace AslClosure.Ports.Tables.Entry
open BinaryLCM.ASL Offside
set_option maxRecDepth 60000
set_option maxHeartbeats 16000000

open Lean Elab Command in
run_cmd do
  let some value := (← getConstInfo ``SharedDocument.raw0).value? true | throwError "missing archive"
  let .lit (.strVal raw) := value | throwError "missing original literal"
  let (a,b) := FlagInputs.walkSpan
  unless raw.toUTF8.extract a b == FlagInputs.walkRaw.toUTF8 do throwError "walker bytes differ"
  let some src := Stage.Syntax.archiveCharacters FlagInputs.walkRaw | throwError "invalid walker"
  let rows := src.splitOn "\n"
  for block in [WalkInputs.low,WalkInputs.common,WalkInputs.grain,WalkInputs.base] do
    let some first := block.head? | throwError "empty block"
    let withoutComment := fun (line : String) => ((line.splitOn "//").head!).trimAscii.toString
    let start := rows.findIdx (· == first)
    unless (rows.drop start).take block.length == block do throwError "original walker slice differs"
    unless [("inputsize = 64 - UInt(TCR_EL1.T0SZ);","hierattrsdisabled = AArch64.HaveHPDExt() &&  TCR_EL1.HPD0 == '1';"),
      ("ps = TCR_EL1.IPS;","update_AP = HaveDirtyBitModifierExt() && update_AF && TCR_EL1.HD == '1';"),
      ("if largegrain then","level = 4 - (1 + ((inputsize - grainsize - 1) DIV stride));"),
      ("case ps of","addrselecttop = inputsize - 1;")].contains (withoutComment first,withoutComment block.getLast!) do
      throwError "wrong walker block boundary"

inductive Block | low | common | grain | base deriving DecidableEq

def path (kind : Block) : Option Code :=
  let rows := match kind with | .low => WalkInputs.low | .common => WalkInputs.common | .grain => WalkInputs.grain | .base => WalkInputs.base
  Stage.Syntax.source ("WalkEntry()" :: rows) "WalkEntry()"

private def low := asl_checked_code% (path .low)
private def common := asl_checked_code% (path .common)
private def grain := asl_checked_code% (path .grain)
private def base := asl_checked_code% (path .base)
def code : Block → Code | .low => low | .common => common | .grain => grain | .base => base

theorem parsed (b : Block) : path b = some (code b) := by cases b <;> rfl

private def tag (key raw : String) : Option String := do
  let left := "<" ++ key ++ ">"
  let right := "</" ++ key ++ ">"
  guard (raw.startsWith left && raw.endsWith right)
  return String.ofList ((raw.toList.drop left.length).take (raw.length - left.length - right.length))

private def field (s : String) : Option (String × Nat × Nat) := do
  let [a,b,c] := (s.toList.splitOn '\n').map String.ofList | none
  let name ← tag "field_name" a
  let hi ← Lexer.decimal (← tag "field_msb" b)
  let lo ← Lexer.decimal (← tag "field_lsb" c)
  guard (lo ≤ hi && hi < 64)
  return (name,hi,lo)

def registerLayout := WalkInputs.fields.mapM field

def readTcr (word : BitVec 64) (name : String) : Option Nat := do
  let (_,hi,lo) ← (← registerLayout).find? (·.1 == name)
  return (word.extractLsb' lo (hi+1-lo)).toNat

def tcr : BitVec 64 := 0x500000527

theorem profile_fields :
    ["T0SZ","TG0","EPD0","E0PD0","NFD0","HPD0","IPS","HA","HD","TBI0","TBI1","SH0","IRGN0","ORGN0"].mapM
      (readTcr tcr) = some [39,0,0,0,0,0,5,0,0,0,0,0,1,1] := by decide +kernel

end AslClosure.Ports.Tables.Entry
