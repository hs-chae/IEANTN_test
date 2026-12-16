"""Regenerate independent proposals. Only the separate verification matters."""
from fractions import Fraction as F
from pathlib import Path
import json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from findsmall import probe
bank=set()
for row in json.load(open('exhaust.json')):
 for _,x in row['scores']:bank.add(F(x))
for n in [223,243,256,269,277,281,289,307,343,361,367,373,379,383,389,397,409,431,467,512,529,625,641,729,841,961,1024,1331,1369,1681,1849,2048,2187,2197,2209,2401,2809,3125,3481,3721]:
 bank.update(probe(n))
for w in sorted(bank):print(w)

