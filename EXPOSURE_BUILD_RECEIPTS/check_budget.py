"""Execute the unchanged C function. Independently reproduce every binary64 addition."""
from fractions import Fraction as Q
import hashlib,json,re,subprocess as sp,sys,tempfile
from pathlib import Path
src=Path(sys.argv[1])/'Solutions/RamanujanNumerics.v3/c/budget.c'
raw=src.read_bytes()
terms=[Q(i) for i in re.search(r'inputs\[7\] = \{([^}]+)\}',raw.decode()).group(1).split(',')]
if len(terms)!=7 or any(Q(float(t))!=t for t in terms):raise ValueError('literal mismatch')
expected=0.0
for t in terms:expected=float(Q(expected)+t)
expected=float(Q(expected)*4096);expected=float(Q(expected)-134);expected=float(Q(expected)-119)
flags=['-std=c11','-O2','-fno-fast-math','-ffp-contract=off','-fexcess-precision=standard','-Wall','-Wextra','-Werror']
with tempfile.TemporaryDirectory() as tmp:
 p=Path(tmp);caller=p/'main.c';exe=p/'result'
 caller.write_text('#include <stdio.h>\nextern double ramanujan_epsilon_bound(void);\nint main(void){printf("%a\\n",ramanujan_epsilon_bound());return 0;}\n')
 sp.run(['gcc',*flags,src,caller,'-o',exe],check=True)
 value=sp.check_output([exe]).decode().strip();actual=float.fromhex(value)
 if expected!=actual or Q(actual)+Q(1,10**10)>Q(2497,250):raise ValueError('output or enclosure mismatch')
 print(json.dumps(dict(source=hashlib.sha256(raw).hexdigest(),binary=hashlib.sha256(exe.read_bytes()).hexdigest(),compiler=sp.check_output(['gcc','--version']).decode().splitlines()[0],flags=flags,output=value,output_exact=str(Q(actual)),upper_allowance='2497/250',error='1/10000000000',agrees=True),indent=2))
