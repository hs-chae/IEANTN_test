from match import *
v=read(ROOT/'receipts/isolation_preflight.json')
require(v['passed'] and len(v['checks'])==41 and all(v['checks'].values()),'preflight')
for a in 'NL prose formal full'.split():
 t=hashdir(ROOT/'compute/network'/('full' if a=='NL' else a))
 sp.run([sys.executable,'-B',ROOT/'tools/live_gate.py','check'+a,a,'probe',t,'32-35'],check=True)
