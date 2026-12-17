p=[838,5628,18410,42520,84920,256828,67660,50467,26002,8860,1802,166]
q=[3,23,87,221,432,1342,462,330,165,55,11,1]
print('''import Mathlib

noncomputable section
namespace Stability
open Real
set_option maxHeartbeats 4000000

def H (t : ℝ) := t^5+t^4+2*t^3+6*t^2+24*t
def E (a b : ℝ) :=
  (a+1)^5 * (H a - 166 - b) / a^6 - (H (a+1)+406+b)^2 / (a+1)^6
def Q (b w : ℝ) :=
  ''' + ' +\n  '.join(f'({r}+b*{s})*w^{i}' for i,(r,s) in enumerate(zip(p,q),1)) + ' + b^2*w^6')
