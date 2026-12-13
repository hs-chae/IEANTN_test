import FreshFP.FFTEntry
open FreshFP FFTCore
def main : IO Unit := do
  let ops := sourceTable
  let mut s := concreteEntry
  let mut visits := Array.replicate ops.size (0 : Nat)
  while s.pc != finishedPC do
    let i := (s.pc-fftProgram.textBase).toNat/4
    visits := visits.modify i (·+1)
    let some t := tick ops s | throw (IO.userError s!"at {s.pc}")
    s := t
  for i in [0:visits.size] do
    if visits[i]! > 0 then IO.println s!"{fftProgram.textBase.toNat+4*i}\t{visits[i]!}"
