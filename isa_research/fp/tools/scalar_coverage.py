"""Record each FFTW scalar artifact instruction, symbol, and concrete visit count."""
from collections import Counter
from pathlib import Path
import subprocess
from elf import ELF
e=ELF('inputs/fftw-scalar.elf')
run=subprocess.check_output(['lake','env','lean','--run','tools/scalar_checkpoints.lean','coverage'],text=True)
counts={int(a):int(n) for a,n in (x.split() for x in run.splitlines())}
lines=['symbol\taddress\tword\tvisits\tassembly']
per_fn=Counter();per_op=Counter();vector_fp=0
for name in ['fftw_coefficient','fftw_output','mt_compute','n1_8','mt_fftw_direct','t2_8','mt_fftw_twiddle']:
    for pc,word,ins in e.disassemble(name):
        n=counts.pop(pc,0);per_fn[name]+=n
        mnemonic=ins.split()[0]
        per_op[mnemonic]+=n
        if mnemonic in ['fadd','fsub','fmul','fdiv'] and ins.split()[1].startswith('v'):
            vector_fp+=n
        lines.append(f"{name}\t{pc:08x}\t{word:08x}\t{n}\t"+ins.replace('\t',' '))
assert not counts
Path('audit/scalar-coverage.tsv').write_text('\n'.join(lines)+'\n')
print('per symbol',dict(per_fn));print('arithmetic',[(k,per_op[k]) for k in ['fadd','fsub','fmul','fdiv']])
print('vector FP',vector_fp,'dynamic sites',sum(int(x.split('\t')[3])>0 for x in lines[1:]))
