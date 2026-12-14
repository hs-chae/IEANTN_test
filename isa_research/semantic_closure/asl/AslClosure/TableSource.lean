import AslClosure.FlagInputs
import AslClosure.StageSyntax

namespace AslClosure.Ports.Tables
open BinaryLCM.ASL

open Lean Meta Elab Command in
run_cmd do
  let some value := (← getConstInfo ``SharedDocument.raw0).value? true | throwError "missing Arm archive"
  let .lit (.strVal raw) := value | throwError "missing original XML literal"
  let span := FlagInputs.walkSpan
  unless raw.toUTF8.extract span.1 span.2 == FlagInputs.walkRaw.toUTF8 do throwError "wrong table-walk bytes"
  let some text := Stage.Syntax.archiveCharacters FlagInputs.walkRaw | throwError "wrong XML markup"
  let lines := text.splitOn "\n"
  let mut next := 0
  for line in FlagInputs.tableRows do
    let tail := lines.drop next
    let pos := tail.findIdx (· == line)
    unless pos < tail.length do throwError "table statement missing or out of order: {line}"
    next := next + pos + 1

structure Layout where
  grain : Nat
  indexShift : Nat
  highestLevel : Nat
  size : Nat
  addressTop : Nat
  xn : Nat
  pxn : Nat
  apHigh : Nat
  apLow : Nat
  guarded : Nat
  deriving DecidableEq

private def bit (lhs : String) (r : Lexer.Line) := do
  let [name,"=","desc","<",k,">",";"] := r.2 | none
  guard (name == lhs)
  Lexer.decimal k

private def num (a : String) := Lexer.decimal a

def parseLayout (rows : List String) : Option Layout := do
  let [grain,stride,level,bottom,idx,address,read,next,output,xn,pxn,ap,gp,result] := rows.flatMap Lexer.lines | none
  let ["grainsize","=",bits,";"] := grain.2 | none
  let ["stride","=","grainsize","-",shift,";"] := stride.2 | none
  guard (level.2 == ["level","=","4","-","(","1","+","(","(","inputsize","-","grainsize","-","1",")","DIV","stride",")",")",";"])
  let ["addrselectbottom","=","(",last,"-","level",")","*","stride","+","grainsize",";"] := bottom.2 | none
  let ["bits","(","52",")","index","=","ZeroExtend","(","inputaddr","<","addrselecttop",":","addrselectbottom",">",":",low,")",";"] := idx.2 | none
  let (lowWidth,lowBits) ← Lexer.literal low
  guard (lowBits == 0 && lowWidth == (← num shift))
  guard (address.2 == ["descaddr.paddress.address","=","baseaddress","OR","index",";"])
  let ["desc","=","_Mem","[","descaddr2",",",size,",","accdesc","]",";"] := read.2 | none
  let ["baseaddress","=","ZeroExtend","(","desc","<",top,":","grainsize",">",":","Zeros","(","grainsize",")",")",";"] := next.2 | none
  guard (output.2 == ["outputaddress","=","ZeroExtend","(","desc","<",top,":","addrselectbottom",">",":",
    "inputaddr","<","addrselectbottom","-","1",":","0",">",")",";"])
  let ["ap","=","desc","<",hi,":",lo,">",":","'1'",";"] := ap.2 | none
  guard (result.2 == ["result.addrdesc.paddress.address","=","outputaddress",";"])
  return ⟨← num bits,← num shift,← num last,← num size,← num top,← bit "xn" xn,← bit "pxn" pxn,
    ← num hi,← num lo,← bit "result.GP" gp⟩

def regular : Layout := ⟨12,3,3,8,47,54,53,7,6,50⟩

theorem parsed : parseLayout FlagInputs.tableRows = some regular := by decide +kernel

end AslClosure.Ports.Tables
