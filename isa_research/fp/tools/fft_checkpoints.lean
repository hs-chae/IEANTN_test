import FreshFP.FFTEntry
open FreshFP FFTCore

def emit (n : Nat) (s : S) : IO Unit :=
  IO.println (String.intercalate "\t"
    ([toString n,toString s.pc.toNat,toString s.flags,toString s.fpsr] ++
      [s.x,s.lo,s.hi,s.mem].map (fun xs =>
        String.intercalate "," (xs.toList.map fun w => toString w.toNat))))

def main (args : List String) : IO Unit := do
  let ops := sourceTable
  if args.contains "table" then
    for op in ops do IO.println ((repr op).pretty 10000)
    return
  let mut s := concreteEntry
  let mut n := 0
  emit 0 s
  while s.pc != finishedPC do
    let some t := tick ops s | throw (IO.userError s!"unsupported at {s.pc}")
    n := n+1
    s := t
    if n % 24 == 0 then emit n s
  if n % 24 != 0 then emit n s
