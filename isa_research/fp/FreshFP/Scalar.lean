import FreshFP.FFTReplay
import FreshFP.ScalarImage
import FreshFP.FftwImage

namespace FreshFP.Scalar
open FFTCore

def layout : Layout := ⟨scalarProgram,0,#[]⟩
def decodeWord (w : Nat) : Option Instr :=
  if w &&& 0xffe00c00 == 0x3c800000 then
    some (.mem false .q (fld w 0 5) none (fld w 5 5) (.imm (signed (fld w 12 9) 9)) .offset)
  else FFTCore.decode w

def chunks : List UInt8 → List (Option Instr)
  | a::b::c::d::rest =>
    decodeWord (a.toNat ||| (b.toNat <<< 8) ||| (c.toNat <<< 16) ||| (d.toNat <<< 24)) :: chunks rest
  | _ => []

def ops := (chunks scalarProgram.text.toList).toArray

abbrev callerSP : W := FFTCore.initialSP+4208
abbrev returnTo : W := 0x430018

def start : S :=
  let x := (((Array.replicate 32 0).set! 0 callerSP).set! 31 callerSP).set! 30 returnTo
  ⟨0x400044,x,Array.replicate 32 0,Array.replicate 32 0,Array.replicate 576 0,0,0⟩

def readWord (s : S) (i : Nat) := getMemIn layout s (callerSP+(8*i).toUInt64)

end FreshFP.Scalar
