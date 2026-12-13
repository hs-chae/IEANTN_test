import FreshFP.Strict

def main : IO Unit := do
  for op in FreshFP.Strict.nuOps do
    IO.println (reprStr op)
