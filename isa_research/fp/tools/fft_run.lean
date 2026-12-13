import FreshFP.FFTEntry
import FreshFP.FftwImage
open FreshFP FFTCore

def main : IO Unit := do
  let ops := sourceTable
  let mut s := concreteEntry
  let mut n := 0
  while s.pc != finishedPC do
    let some t := tick ops s | throw (IO.userError s!"at PC {s.pc.toNat}, after {n} steps; {repr (ops[(s.pc-fftProgram.textBase).toNat/4]?)}")
    n := n+1
    s := t
  IO.println s!"{n} steps, FPSR {s.fpsr}"
  for i in List.range 17 do
    let some w := coeff s i | throw (IO.userError s!"missing {i}")
    IO.println s!"{i} {w.toNat} {w == fftwExpected[i]!}"
