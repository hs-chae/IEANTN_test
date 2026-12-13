import FreshFP.Strict

open FreshFP FreshFP.Strict

def emit (i : Nat) (s : Strict.State) : IO Unit :=
  IO.println (String.intercalate "\t" [toString i,toString s.pc.toNat,toString s.flags,
    toString s.fpsr,String.intercalate "," (s.x.toList.map fun w => toString w.toNat),
    String.intercalate "," (s.v.toList.map fun w => toString w.toNat)])

def main : IO Unit := do
  let ops := nuOps
  for j in [0:ops.size] do
    if ops[j]!.isNone then throw (IO.userError s!"undecoded site {j}")
  let mut s := nuStart
  let mut n := 0
  emit 0 s
  while s.pc != 0x430010 do
    let some t := tick strictNu ops s | throw (IO.userError s!"unsupported at {s.pc} after {n}")
    n := n+1
    s := t
    if n%24 == 0 then emit n s
  if n%24 != 0 then emit n s
