"""Render checked row proofs from the numerical fixture."""
from pathlib import Path
import re
src = Path("ISAIndependent/Application/Fixture.lean").read_text()
items = list(map(int,re.search(r'def expected : List Nat := \[(.*?)\]',src,re.S)[1].replace("\n","").split(",")))
out = ["""import ISAIndependent.Application.Route

namespace FreshA64.Application

set_option maxRecDepth 100000
set_option maxHeartbeats 0

"""]
for j in reversed(range(len(items))):
    p,lo = items[j],items[j-1] if j else 3273
    last=j+1==len(items)
    tail = "[]" if last else f"suffix{j+1}"
    out += [f"private def suffix{j} : List Nat := {p} :: {tail}\n",
            f"private theorem proof{j} : Rows {j} {lo} suffix{j} :=\n"]
    if last:
        out += [f"  .last (by decide) (by decide +kernel : Accept {lo} {p}) (by decide)\n\n"]
    else:
        out += [f"  .more (by decide) (by decide +kernel : Accept {lo} {p}) (by decide) (by decide) proof{j+1}\n\n"]
out += ["""theorem checked_rows : Rows 0 3273 expected := proof0

end FreshA64.Application
"""]
Path("ISAIndependent/Application/Certificate.lean").write_text("".join(out))
print("max candidate descent",max((126*lo-1)//125-p for lo,p in zip([3273]+items,items)))
