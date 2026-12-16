"""Verify that the displayed directed decimal enclosures are correct even for negative numbers."""
from pathlib import Path
import ast
from fractions import Fraction as F
import json
for name in ('root.py','crossings.py'):
 src=ast.parse(Path(name).read_text())
 fn,=[t for t in src.body if isinstance(t,ast.FunctionDef)and t.name=='show']
 env={}
 exec(compile(ast.Module([fn],type_ignores=[]),name,'exec'),env)
 for n in (1,4,24,30):
  for den in (3,100,100000000000000000000000001):
   for num in (-10**30,-104,-4,-1,0,1,4,111,10**30):
    x=F(num,den);unit=F(1,10**n)
    lo=F(env['show'](x,n));hi=F(env['show'](x+unit,n))
    if not lo<=x<hi or hi-lo!=unit:raise ValueError('display')
for row in json.load(open('crossings.json')):
 for key in ('x','left','right','Y_at_a'):
  if key in row:
   a,b=map(F,row[key])
   if not 0<b-a<=F(1,10**24):raise ValueError((row['a'],key))
 if row['c']=='0'and row['Y_at_a']!=['-0.000002098147766087424360','-0.000002098147766087424359']:
  raise ValueError('negative endpoint')
print('Directed decimal formatting passed, including the negative obstruction.')

