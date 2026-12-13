"""Generate replay witnesses for the complete strict FFTW numerical interval."""
import subprocess
import sys
from pathlib import Path
scalar="--scalar" in sys.argv
compiler="scalar_checkpoints" if scalar else "fft_checkpoints"
ns="FreshFP.Scalar" if scalar else "FreshFP.FFTCore"
initialImport="FreshFP.Scalar" if scalar else "FreshFP.FFTCore"
tabName="scalarTable" if scalar else "fftOps"
base= "ops" if scalar else "sourceTable"
dirName="ScalarCertificates" if scalar else "FFTCertificates"
decodedName="DecodedScalar" if scalar else "DecodedFFT"
traceName="traceIn layout" if scalar else "trace"
finalName="scalarFinal" if scalar else "finalFFT"
entryName="Scalar.start" if scalar else "concreteEntry"
def run(*args):
    return subprocess.check_output(["lake","env","lean","--run","tools/"+compiler+".lean",*args],text=True).splitlines()
ops=run("table")
ops=[x.replace("FreshFP.FFTCore.Instr.",".").replace("FreshFP.FFTCore.Alu.",".").replace("FreshFP.FFTCore.Bank.",".").replace("FreshFP.FFTCore.Mode.",".").replace("FreshFP.FFTCore.Offset.",".").replace("FreshFP.Float64.BinOp.",".") for x in ops]
rows=[]
for line in run():
    n,pc,flags,fpsr,*arrays=line.split("\t")
    rows.append((int(n),"⟨"+pc+","+",".join("#["+a+"]" for a in arrays)+","+flags+","+fpsr+"⟩"))
header=f"\nnamespace {ns}\n"+("open FreshFP.FFTCore\n" if scalar else "")+"\nset_option maxRecDepth 131072\nset_option maxHeartbeats 0\n\n"
end=f"\nend {ns}\n"
Path(f"FreshFP/{decodedName}.lean").write_text(f"import {initialImport}\n"+header+f"def {tabName} : Array (Option Instr) := #[\n  "+",\n  ".join(ops)+f"]\n\ntheorem checkedTable : {base} = {tabName} := by decide +kernel\n"+end)
parts=(len(rows)-2)//12+1
for batch in range(parts):
    first=12*batch; last=min(first+12,len(rows)-1)
    out=[f"import FreshFP.{decodedName}\n"+header]
    for i in range(first,last+1):
        out.append(f"def c{batch}_{i} : S := {rows[i][1]}\n")
    for i in range(first,last):
        steps=rows[i+1][0]-rows[i][0]
        out.append(f"theorem h{batch}_{i} : {traceName} {tabName} {steps} c{batch}_{i} = some c{batch}_{i+1} := by rfl\n")
    directory=Path("FreshFP")/dirName;directory.mkdir(exist_ok=True)
    (directory/f"Block{batch}.lean").write_text("".join(out)+end)
out=[f"import FreshFP.{dirName}.Block{i}\n" for i in range(parts)]
out+=["import "+("FreshFP.ScalarStop" if scalar else "FreshFP.FFTEntry")+"\nimport FreshFP.FFTReplay\nimport FreshFP.FftwImage\n",header,"private abbrev appendTrace := appendTraceIn "+("layout" if scalar else "vectorLayout")+"\n\n"]
for b in range(parts):
    f=12*b;l=min(f+12,len(rows)-1)
    out += [f"private theorem batch{b} : {traceName} {tabName} {rows[l][0]-rows[f][0]} c{b}_{f} = some c{b}_{l} := by\n"]
    for i in range(f,l-1):
        out += [f"  refine appendTrace _ {rows[i+1][0]-rows[i][0]} {rows[l][0]-rows[i+1][0]} _ _ _ h{b}_{i} ?_\n"]
    out += [f"  exact h{b}_{l-1}\n\n"]
last=len(rows)-1;total=rows[last][0]
out += [f"def {finalName} := c{parts-1}_{last}\n\ntheorem "+("scalarTrace" if scalar else "strictFFTBody")+f" : {traceName} {base} {total} {entryName} = some {finalName} := by\n  rw [checkedTable]\n"]
for b in range(parts-1):
    f=12*b;l=f+12
    out += [f"  refine appendTrace _ {rows[l][0]-rows[f][0]} {total-rows[l][0]} _ _ _ batch{b} ?_\n"]
out += [f"  exact batch{parts-1}\n\n"]
if scalar:
    out += [f"""theorem scalarFirstReturn : runUntil ops {total} Scalar.start = some scalarFinal := by
  apply trace_first _ _ _ _ scalarTrace (by decide)
  intro u hu
  have hmiss : scalarTable[(returnTo-layout.im.textBase).toNat/4]? = none := by decide
  simp [tickIn, hu, checkedTable, hmiss]

theorem scalarCoefficients :
    scalarFinal.pc = returnTo ∧ scalarFinal.fpsr = 16 ∧
    (List.range 17).mapM (readWord scalarFinal) = some fftwExpected.toList := by decide +kernel

theorem scalarPreservesABI :
    scalarFinal.x[31]! = callerSP ∧
    (∀ i : Fin 11, scalarFinal.x[19+i.val]! = Scalar.start.x[19+i.val]!) ∧
    (∀ i : Fin 8, scalarFinal.lo[8+i.val]! = Scalar.start.lo[8+i.val]!) := by decide +kernel
"""]
else:
    out += ["""theorem strictFFTValues :
    finalFFT.pc = 0x210c1c ∧ finalFFT.fpsr = 16 ∧
    (List.range 17).mapM (coeff finalFFT) = some fftwExpected.toList := by decide +kernel
"""]
Path("FreshFP/"+("ScalarComplete" if scalar else "FFTComplete")+".lean").write_text("".join(out)+end)
