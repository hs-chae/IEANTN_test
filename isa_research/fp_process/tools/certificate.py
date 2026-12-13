"""Format untrusted candidate checkpoints as short chains of kernel definitional equalities."""
import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
HEADER = ("\nnamespace ScalarProcess\nopen FreshFP FFTCore\n"
          "set_option maxRecDepth 131072\nset_option maxHeartbeats 0\n")
END = "\nend ScalarProcess\n"
MILESTONES = [0, 5411, 5415, 10810, 10814]

def emit(table, directory):
    rows = {}
    for line in table.read_text().splitlines():
        n, pc, flags, fpsr, *arrays = line.split("\t")
        assert len(arrays)==4 and int(n) not in rows
        rows[int(n)] = "⟨"+pc+","+",".join("#["+a+"]" for a in arrays)+","+flags+","+fpsr+"⟩"
    assert all(n in rows for n in MILESTONES)
    assert max(rows)==MILESTONES[-1]
    around = list(rows)
    assert around==sorted(around) and max(b-a for a,b in zip(around,around[1:]))<=24
    ids = []
    stage_lengths = []
    blocks = directory/"Blocks"
    blocks.mkdir(parents=True, exist_ok=True)
    for stage,(a,b) in enumerate(zip(MILESTONES,MILESTONES[1:])):
        indices=[n for n in around if a<=n<=b]
        stage_ids=[]
        for off in range(0,len(indices)-1,12):
            window=indices[off:off+13]
            i=len(ids)
            ids.append(i)
            stage_ids.append((i,window[0],window[-1]))
            out=["import ScalarProcess.Trace\n",HEADER, f"namespace Block{i}\n"]
            for n in window:
                out.append(f"def s{n} : S := {rows[n]}\n")
            for left,right in zip(window,window[1:]):
                out.append(f"theorem t{left} : trace Scalar.scalarTable {right-left} s{left} = some s{right} := rfl\n")
            lo,hi=window[0],window[-1]
            out.append(f"theorem verified : trace Scalar.scalarTable {hi-lo} s{lo} = some s{hi} :=\n")
            for left,right in zip(window[:-2],window[1:-1]):
                out.append(f"  append _ {right-left} {hi-right} _ _ _ t{left} <|\n")
            out += [f"  t{window[-2]}\n",f"end Block{i}\n",END]
            (blocks/f"B{i}.lean").write_text("".join(out))
        stage_lengths.append(stage_ids)
    out=[f"import ScalarProcess.Blocks.B{i}\n" for i in ids]
    out += [HEADER]
    for i,n in enumerate(MILESTONES[1:]):
        j=stage_lengths[i][-1][0]
        out.append(f"def state{n} := Block{j}.s{n}\n")
    for i,parts in enumerate(stage_lengths):
        a,b=MILESTONES[i:i+2]
        source=f"state{a}" if a else "initial"
        out.append(f"theorem stage{i} : trace Scalar.ops {b-a} {source} = some state{b} := by\n  rw [Scalar.checkedTable]\n")
        for j,l,r in parts[:-1]:
            out.append(f"  refine append _ {r-l} {b-r} _ _ _ Block{j}.verified ?_\n")
        out.append(f"  exact Block{parts[-1][0]}.verified\n")
    out += [END]
    (directory/"Stages.lean").write_text("".join(out))

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("rows",type=Path)
    p.add_argument("output",type=Path)
    args=p.parse_args()
    emit(args.rows,args.output)
