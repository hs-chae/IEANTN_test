import AslClosure.WalkEntrySource

namespace AslClosure.Ports.Tables.Gate
open BinaryLCM BinaryLCM.ASL Offside
set_option maxRecDepth 65000
set_option maxHeartbeats 18000000

open Lean Elab Command in
run_cmd do
  let some body := Stage.Syntax.archiveCharacters FlagInputs.walkRaw | throwError "invalid walker"
  unless body.splitOn "\n" == WalkInputs.whole do throwError "whole walker mismatch"
  let head := (Lexer.lines (String.intercalate " " ((WalkInputs.whole.drop 8).take 3))).map Prod.snd
  unless head == [["TLBRecord","AArch64.TranslationTableWalk","(","bits","(","52",")","ipaddress",",","boolean","s1_nonsecure",",",
      "bits","(","64",")","vaddress",",","AccType","acctype",",","boolean","iswrite",",","boolean","secondstage",",",
      "boolean","s2fs1walk",",","integer","size",")"]] do throwError "walker formals differ"

def rows := WalkInputs.whole
def block (a b : Nat) : List String := (rows.drop a).take (b-a)
def parseBlock (xs : List String) := Stage.Syntax.source ("Section()" :: xs) "Section()"
def failed := parseBlock (block 292 298)
def gateCode := asl_checked_code% failed

private def gateSvc (found disabled : Bool) : Service Unit Unit where
  condition ts _ := if ts == ["!","basefound","|","|","disabled"] then some (!found || disabled) else none
  «matches» _ _ _ := none
  atom _ _ := none

def baseAllowed (found disabled : Bool) : Bool := Option.isSome do
  let p ← failed
  let .next () ← p.run (gateSvc found disabled) () | none
  pure ()

theorem pass_gate : baseAllowed true false = true := by
  have gate : failed = some gateCode := by rfl
  rw [baseAllowed,gate]; rfl

end AslClosure.Ports.Tables.Gate
