"""Generate untrusted state checkpoints. The Lean kernel verifies each transition segment."""
from pathlib import Path
import subprocess

def lean(tool):
    return subprocess.check_output(["lake","env","lean","--run","tools/"+tool+".lean"],text=True)

ops=lean("print_ops").splitlines()
ops=[o.replace("FreshFP.Strict.Op.",".").replace("FreshFP.Float64.BinOp.",".") for o in ops]
rows=[]
for row in lean("strict_checkpoints").splitlines():
    n,pc,flags,fpsr,x,v=row.split("\t")
    rows.append((int(n),f"⟨{pc},#[{x}],#[{v}],{flags},{fpsr}⟩"))
out=["import FreshFP.Strict\n\nnamespace FreshFP.Strict\n\nset_option maxRecDepth 65536\nset_option maxHeartbeats 0\n\n"]
out+=["def decodedNu : Array (Option Op) := #[\n  "+",\n  ".join(ops)+"]\n\n",
      "theorem checkedDecode : table strictNu = decodedNu := by decide +kernel\n\n"]
out+=["end FreshFP.Strict\n"]
Path("FreshFP/DecodedNu.lean").write_text("".join(out))
for batch in range((len(rows)-2)//16+1):
    first=16*batch
    last=min(first+16,len(rows)-1)
    lines=["import FreshFP.DecodedNu\n\nnamespace FreshFP.Strict\n\nset_option maxRecDepth 65536\nset_option maxHeartbeats 0\n\n"]
    for i in range(first,last+1): lines+=[f"def c{batch}_{i} : State := {rows[i][1]}\n"]
    for i in range(first,last):
        steps=rows[i+1][0]-rows[i][0]
        lines+=[f"theorem h{batch}_{i} : trace strictNu decodedNu {steps} c{batch}_{i} = some c{batch}_{i+1} := by decide +kernel\n"]
    lines+=["end FreshFP.Strict\n"]
    directory=Path("FreshFP/Certificates");directory.mkdir(exist_ok=True)
    (directory/f"Block{batch}.lean").write_text("".join(lines))
parts=(len(rows)-2)//16+1
out=[f"import FreshFP.Certificates.Block{k}\n" for k in range(parts)]
out+=["import FreshFP.Trace\n\nnamespace FreshFP.Strict\n\nset_option maxRecDepth 65536\n\n"]
for batch in range(parts):
    first=batch*16; last=min(first+16,len(rows)-1)
    out += [f"private theorem batch{batch} : trace strictNu decodedNu {rows[last][0]-rows[first][0]} c{batch}_{first} = some c{batch}_{last} := by\n"]
    for i in range(first,last-1):
        delta=rows[i+1][0]-rows[i][0]
        rest=rows[last][0]-rows[i+1][0]
        out+=[f"  refine trace_append _ _ {delta} {rest} _ _ _ h{batch}_{i} ?_\n"]
    out += [f"  exact h{batch}_{last-1}\n\n"]
last=len(rows)-1; steps=rows[-1][0]
out+=[f"def strictFinal := c{parts-1}_{last}\n\n",
      f"theorem completeTrace : trace strictNu (table strictNu) {steps} nuStart = some strictFinal := by\n  rw [checkedDecode]\n"]
for batch in range(parts-1):
    n=rows[16*(batch+1)][0]
    out += [f"  refine trace_append _ _ {n-rows[batch*16][0]} {steps-n} _ _ _ batch{batch} ?_\n"]
out+=[f"  exact batch{parts-1}\n\n",
      f"""theorem strictNuFirstReturn : stopAt strictNu (table strictNu) 0x430010 {steps} nuStart = some strictFinal := by
  apply firstReturn _ _ _ _ _ _ completeTrace (by decide)
  intro u hu
  have hmiss : decodedNu[((0x430010 : UInt64)-strictNu.textBase).toNat / 4]? = none := by decide
  simp [tick, hu, checkedDecode, hmiss]

theorem strictNuValue :
    strictFinal.pc = 0x430010 ∧ strictFinal.v[0]! = 0x3ea54461706c938b ∧
    strictFinal.fpsr = 0x10 := by decide +kernel

end FreshFP.Strict
"""]
Path("FreshFP/StrictReturn.lean").write_text("".join(out))
