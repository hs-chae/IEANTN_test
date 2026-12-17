"""Independent deterministic supplementary arithmetic. No participants or network."""
from pathlib import Path
import sys,subprocess as sp
root=Path(__file__).resolve().parents[1]
for cmd,key in [(['medium.py'],'medium.json'),(['polynomial.py'],'polynomial.json'),(['jump.py'],'jump.json'),(['density.py'],'density.json'),(['boundary.py'],'boundary.json'),(['edge.py'],'edge.json'),(['divisor.py'],'divisor.jsonl'),(['divisor.py','197','199','211','361'],'more-divisors.jsonl'),(['profile.py'],'profile.json')]:
 got=sp.check_output([sys.executable,'-IB','-OO',*cmd],cwd=root/'repro')
 if got!=(root/'study'/key).read_bytes():raise ValueError(key)
 print('match',key,flush=True)
