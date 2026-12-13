"""Generate replay witnesses for the complete strict FFTW numerical interval."""
import subprocess
from pathlib import Path
def run(*args):
    return subprocess.check_output(["lake","env","lean","--run","tools/fft_checkpoints.lean",*args],text=True).splitlines()
ops=run("table")
ops=[x.replace("FreshFP.FFTCore.Instr.",".").replace("FreshFP.FFTCore.Alu.",".").replace("FreshFP.FFTCore.Bank.",".").replace("FreshFP.FFTCore.Mode.",".").replace("FreshFP.FFTCore.Offset.",".").replace("FreshFP.Float64.BinOp.",".") for x in ops]
rows=[]
for line in run():
    n,pc,flags,fpsr,*arrays=line.split("\t")
    rows.append((int(n),"⟨"+pc+","+",".join("#["+a+"]" for a in arrays)+","+flags+","+fpsr+"⟩"))
header="\nnamespace FreshFP.FFTCore\n\nset_option maxRecDepth 131072\nset_option maxHeartbeats 0\n\n"
end="\nend FreshFP.FFTCore\n"
Path("FreshFP/DecodedFFT.lean").write_text("import FreshFP.FFTCore\n"+header+"def fftOps : Array (Option Instr) := #[\n  "+",\n  ".join(ops)+"]\n\ntheorem checkedTable : sourceTable = fftOps := by decide +kernel\n"+end)
parts=(len(rows)-2)//12+1
for batch in range(parts):
    first=12*batch; last=min(first+12,len(rows)-1)
    out=["import FreshFP.DecodedFFT\n"+header]
    for i in range(first,last+1):
        out.append(f"def c{batch}_{i} : S := {rows[i][1]}\n")
    for i in range(first,last):
        steps=rows[i+1][0]-rows[i][0]
        out.append(f"theorem h{batch}_{i} : trace fftOps {steps} c{batch}_{i} = some c{batch}_{i+1} := by rfl\n")
    directory=Path("FreshFP/FFTCertificates");directory.mkdir(exist_ok=True)
    (directory/f"Block{batch}.lean").write_text("".join(out)+end)
out=[f"import FreshFP.FFTCertificates.Block{i}\n" for i in range(parts)]
out+=["import FreshFP.FFTEntry\nimport FreshFP.FFTReplay\nimport FreshFP.FftwImage\n",header,
"""private abbrev appendTrace := appendTraceIn vectorLayout

"""]
for b in range(parts):
    f=12*b;l=min(f+12,len(rows)-1)
    out += [f"private theorem batch{b} : trace fftOps {rows[l][0]-rows[f][0]} c{b}_{f} = some c{b}_{l} := by\n"]
    for i in range(f,l-1):
        out += [f"  refine appendTrace _ {rows[i+1][0]-rows[i][0]} {rows[l][0]-rows[i+1][0]} _ _ _ h{b}_{i} ?_\n"]
    out += [f"  exact h{b}_{l-1}\n\n"]
last=len(rows)-1;total=rows[last][0]
out += [f"def finalFFT := c{parts-1}_{last}\n\ntheorem strictFFTBody : trace sourceTable {total} concreteEntry = some finalFFT := by\n  rw [checkedTable]\n"]
for b in range(parts-1):
    f=12*b;l=f+12
    out += [f"  refine appendTrace _ {rows[l][0]-rows[f][0]} {total-rows[l][0]} _ _ _ batch{b} ?_\n"]
out += [f"  exact batch{parts-1}\n\n",
"""theorem strictFFTValues :
    finalFFT.pc = 0x210c1c ∧ finalFFT.fpsr = 16 ∧
    (List.range 17).mapM (coeff finalFFT) = some fftwExpected.toList := by decide +kernel
"""]
Path("FreshFP/FFTComplete.lean").write_text("".join(out)+end)
