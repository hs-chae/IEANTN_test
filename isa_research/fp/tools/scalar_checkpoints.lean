import FreshFP.Scalar
open FreshFP FFTCore Scalar

def emit (n : Nat) (s : S) : IO Unit :=
  IO.println (String.intercalate "\t"
    ([toString n,toString s.pc.toNat,toString s.flags,toString s.fpsr] ++
      [s.x,s.lo,s.hi,s.mem].map (fun xs =>
        String.intercalate "," (xs.toList.map fun w => toString w.toNat))))

def main (args : List String) : IO Unit := do
  let code := Scalar.ops
  if args.contains "table" then
    for i in code do IO.println ((repr i).pretty 10000)
    return
  let mut s := Scalar.start
  let mut n := 0
  let mut visits := Array.replicate code.size (0 : Nat)
  if args.isEmpty then emit n s
  while s.pc != returnTo do
    let i := (s.pc-scalarProgram.textBase).toNat/4
    visits := visits.modify i (·+1)
    let some t := tickIn layout code s | throw (IO.userError s!"at PC {s.pc}, after {n} steps; {repr code[i]?}")
    s := t
    n := n+1
    if args.isEmpty && n%24 == 0 then emit n s
  if args.isEmpty && n%24 != 0 then emit n s
  if args.contains "report" then
    IO.println s!"{n} steps, FPSR={s.fpsr}"
    IO.println s!"{(List.range 17).mapM (readWord s) == some fftwExpected.toList}"
  if args.contains "coverage" then
    for j in [0:code.size] do
      if visits[j]! > 0 then IO.println s!"{scalarProgram.textBase.toNat+4*j}\t{visits[j]!}"
