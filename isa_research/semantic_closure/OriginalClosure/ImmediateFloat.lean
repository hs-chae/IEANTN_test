import OriginalClosure.DupDecode
import MoveXML

namespace OriginalClosure.ImmediateFloat
open SemanticFP.Procedure FreshFP

structure Expand where
  exp16 : Nat
  exp32 : Nat
  exp64 : Nat
  signIndex : Nat
  topIndex : Nat
  repIndex : Nat
  fixedExpBits : Nat
  expHigh : Nat
  expLow : Nat
  fracHigh : Nat
  fracLow : Nat
  fixedFracBits : Nat
  deriving DecidableEq, Repr

private def parseExpand : Reader Expand := do
  expect 0 (tokens! "bits ( N ) VFPExpandImm ( bits ( 8 ) imm8 )")
  expect 4 (tokens! "assert N IN { 16 , 32 , 64 } ;")
  let [e16,e32,e64] ← takeRow 4 (tokens! "constant integer E = ( if N == 16 then ? elsif N == 32 then ? else ? ) ;") | failure
  expect 4 (tokens! "constant integer F = N - E - 1 ;")
  let sign ← one 4 (tokens! "sign = imm8 < ? > ;")
  let [top,rep,n,hi,lo] ← takeRow 4 (tokens! "exp = NOT ( imm8 < ? > ) : Replicate ( imm8 < ? > , E - ? ) : imm8 < ? : ? > ;") | failure
  let [fh,fl,used] ← takeRow 4 (tokens! "frac = imm8 < ? : ? > : Zeros ( F - ? ) ;") | failure
  expect 4 (tokens! "return sign : exp : frac ;")
  return ⟨←nat e16,←nat e32,←nat e64,←nat sign,←nat top,←nat rep,←nat n,←nat hi,←nat lo,←nat fh,←nat fl,←nat used⟩

private def parseDecode : Reader (Nat × Nat × Nat) := do
  expect 0 (tokens! "integer d = UInt ( Rd ) ;")
  expect 0 (tokens! "integer datasize ;")
  expect 0 (tokens! "case ftype of")
  let a ← one 4 (tokens! "when '00' datasize = ? ;")
  let b ← one 4 (tokens! "when '01' datasize = ? ;")
  expect 4 (tokens! "when '10' UNDEFINED ;")
  expect 4 (tokens! "when '11'")
  expect 8 (tokens! "if HaveFP16Ext ( ) then")
  let h ← one 12 (tokens! "datasize = ? ;")
  expect 8 (tokens! "else")
  expect 12 (tokens! "UNDEFINED ;")
  expect 0 (tokens! "bits ( datasize ) imm = VFPExpandImm ( imm8 ) ;")
  return (←nat a,←nat b,←nat h)

private def parseBody : Reader Unit := do
  expect 0 (tokens! "CheckFPAdvSIMDEnabled64 ( ) ;")
  expect 0 (tokens! "V [ d ] = imm ;")

def rules := readAll parseExpand MoveXML.expand
def sizes := readAll parseDecode MoveXML.decodeImm
def body := readAll parseBody MoveXML.executeImm

set_option cbv.maxSteps 2000000
theorem source : rules=some ⟨5,8,11,7,6,6,3,5,4,3,0,4⟩ ∧ sizes=some (32,64,16) ∧ body=some () := by cbv

def width (fp16 : Bool) (ftype : Fin 4) : Option Nat := do
  let (s,d,h) ← sizes
  match ftype.val with
  | 0 => some s | 1 => some d | 3 => if fp16 then some h else none | _ => none

theorem formats (fp16 : Bool) : width fp16 0=some 32 ∧ width fp16 1=some 64 ∧
    width fp16 2=none ∧ width fp16 3=(if fp16 then some 16 else none) := by simp [width,source.2.1]

private def slice (w : BitVec 8) (hi lo : Nat) := (w.extractLsb' lo (hi+1-lo)).toNat

def assemble (r : Expand) (w : BitVec 8) (n : Nat) : Nat :=
  let e := if n=16 then r.exp16 else if n=32 then r.exp32 else r.exp64
  let f := n-e-1
  let repeatWidth := e-r.fixedExpBits
  let repeatValue := if w.getLsbD r.repIndex then 2^repeatWidth-1 else 0
  let lowWidth := r.expHigh+1-r.expLow
  let exponent := ((if w.getLsbD r.topIndex then 0 else 1) * 2^repeatWidth + repeatValue) * 2^lowWidth + slice w r.expHigh r.expLow
  (if w.getLsbD r.signIndex then 2^(n-1) else 0) + exponent*2^f + slice w r.fracHigh r.fracLow*2^(f-r.fixedFracBits)

def expanded (w : BitVec 8) (n : Nat) : Option Nat := do
  let r ← rules
  guard (n=16 || n=32 || n=64)
  return assemble r w n

private theorem originals : ∀ w : Fin 256,
    (assemble ⟨5,8,11,7,6,6,3,5,4,3,0,4⟩ (.ofFin w) 64).toUInt64=Strict.expandImm w.val := by decide +kernel

theorem all_double (w : BitVec 8) : (expanded w 64).map Nat.toUInt64=some (Strict.expandImm w.toNat) := by
  simpa [expanded,source.1] using congrArg some (originals w.toFin)

def layout := FPControl.diagram MoveXML.classImm MoveXML.encodingImm
theorem source_mask : layout=some ⟨⟨0xffe01fe0,0x1e601000⟩,
    [("Rd",0,5),("imm5",5,5),("imm8",13,8),("ftype",22,2),("S",29,1),("M",31,1)]⟩ := by cbv

end OriginalClosure.ImmediateFloat
