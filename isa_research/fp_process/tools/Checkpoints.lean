import ScalarProcess.Machine
open FreshFP FFTCore ScalarProcess

def emit (n : Nat) (s : S) : IO Unit := do
  let arrays := [s.x,s.lo,s.hi,s.mem].map fun a =>
    String.intercalate "," (a.toList.map fun v => toString v.toNat)
  IO.println <| String.intercalate "\t" ([toString n,toString s.pc.toNat,
    toString s.flags,toString s.fpsr] ++ arrays)

def main : IO Unit := do
  let mut s := initial
  let mut count := 0
  emit 0 s
  while s.pc != syscallPC do
    let some t := step Scalar.scalarTable s
      | throw (IO.userError s!"stuck after {count} steps at {s.pc.toNat}")
    s := t
    count := count+1
    if count%24==0 || [0x430008,0x400044,0x430018,0x430028].contains s.pc.toNat then
      emit count s
