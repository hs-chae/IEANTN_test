"""Independent enumeration over the exact candidate cube and the frozen RET claim."""
from collections import Counter
import csv
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(HERE))
import return_row
import verify

def rows(path):
    with path.open() as stream:
        return list(csv.DictReader(stream))

bank = HERE.parent/"broad/data"
fixed,base = 0xbfa0ec00,0xb8206800
patterns = []
for key in ("dm","sb"):
    compatible = []
    for r in rows(bank/(key+"-patterns.csv")):
        mask,val = int(r["mask"],16),int(r["value"],16)
        if not ((val^base)&mask&fixed):
            compatible.append((r["id"],mask,val))
    patterns.append(compatible)

counts = Counter()
seen = set()
for gap in range(1 << (32-fixed.bit_count())):
    word = base
    counter = gap
    for pos in range(32):
        if not (fixed >> pos) & 1:
            word |= (counter&1) << pos
            counter >>= 1
    fields = ((word>>30)&1,(word>>22)&1,(word>>5)&31,(word>>16)&31,word&31,(word>>12)&1)
    seen.add(fields)
    counts[tuple(next((k for k,m,v in table if word&m==v),"outside") for table in patterns)] += 1
assert len(seen)==262144 and counts=={("dm.679","sb.339"):262144}
spec = json.loads((HERE/"SCOPE.json").read_text())
ledger = {r["id"]:r for r in rows(HERE/"obligations.csv")}
memory = "G6.pair.dm.679.sb.339"
assert memory not in verify.VALIDATORS and ledger[memory]["status"]=="IN_PROGRESS"
assert sum(verify.check().values())==1164
ret = ledger[return_row.KEY]
return_row.validate(spec,ret)
try:
    return_row.validate(spec,dict(ret,status="PROVED_EQUIVALENCE"))
except ValueError:
    pass
else:
    raise AssertionError("invalid trace equality passed the RET validator")
print("262144 distinct six-field tuples in exactly dm.679/sb.339, no published whole-row validator")
print("32 RET words validated as discrepancy, rejected equality mutation, 1164 frozen obligations remain")
