import ASL.LocalValues

open BinaryLCM BinaryLCM.ASL BinaryLCM.ASL.Local

/-- Inspect the first (effective) binding after replaying the complete baseline
    decoder. Shadowed declarations from the assignment history are excluded. -/
def main : IO Unit := do
  for i in List.finRange 41 do
    let some env := localsAt i | throw (IO.userError s!"decode failed at {i}")
    unless env == frozenEnv i.val do throw (IO.userError s!"frozen mismatch at {i}")
    IO.println s!"word\t{i.val}\t{(loadedWord i.val).toNat}"
    let mut seen : List String := []
    for (name, value) in env do
      unless seen.contains name do
        seen := name :: seen
        let encoded := match value with
          | .num n => s!"int\t{n}"
          | .flag b => s!"bool\t{b}"
          | .enum tag => s!"enum\t{tag}"
          | .bits w v => s!"bits\t{w}:{v}"
          | .unset => "unset\tunset"
        IO.println s!"local\t{i.val}\t{name}\t{encoded}"
