from pathlib import Path
import sys
d=Path(__file__).resolve().parent
goal=(d/'Goal.txt').read_text()
goal=goal.replace('theorem deliver ','def PortExpected : Prop := ∀ ').replace(')) :\n    ∃',')),\n    ∃')
result='import Answer\nimport Lean\nset_option maxHeartbeats 0\n'+goal+'''
theorem consumed : PortExpected := @deliver
#print axioms consumed
#print axioms deliver
#check @deliver
''' + (d/'traverse.txt').read_text()
with Path(sys.argv[1]).open('x') as f:f.write(result)
