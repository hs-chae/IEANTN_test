"""Build wrapper proof modules into an empty directory against a rebuilt FreshFP dependency."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[1]
HERE=ROOT/"ScalarProcess"

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--fp-oleans",type=Path,required=True)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--jobs",type=int,default=4)
    p.add_argument("--verify-sources",action="store_true")
    a=p.parse_args()
    out=a.out.resolve()
    lib=a.fp_oleans.resolve()
    if not (lib/"FreshFP/DecodedScalar.olean").is_file():
        raise ValueError("build FreshFP.DecodedScalar first")
    out.mkdir(parents=True,exist_ok=True)
    if any(out.iterdir()):
        raise ValueError("specify an empty output directory")
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[out,lib])))
    def run(args,**kwargs):
        return subprocess.run(args,cwd=ROOT,env=env,check=True,**kwargs)
    def compile(path):
        name=path.relative_to(ROOT)
        dest=out/name.with_suffix(".olean")
        dest.parent.mkdir(parents=True,exist_ok=True)
        run(["lean","-s","65536","-o",dest,name])
        print(name,flush=True)
    run([sys.executable,"-B","tools/extract.py","--check"])
    for mod in ["Image","Machine","Trace"]:
        compile(HERE/(mod+".lean"))
    if a.verify_sources:
        chk=out/"checkpoints.tsv"
        with chk.open("w") as stream:
            run(["lean","--run","tools/Checkpoints.lean"],stdout=stream)
        tmp=out/"regenerated"
        run([sys.executable,"-B","tools/certificate.py",chk,tmp])
        for file in tmp.rglob("*.lean"):
            if file.read_bytes()!=(HERE/file.relative_to(tmp)).read_bytes():
                raise ValueError("generated certificate differs: "+str(file))
    blocks=sorted((HERE/"Blocks").glob("B*.lean"),key=lambda f:int(f.stem[1:]))
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        list(pool.map(compile,blocks))
    for mod in ["Stages","Result","Audit"]:
        compile(HERE/(mod+".lean"))
    names=["ScalarProcess."+mod for mod in ["Image","Machine","Trace"]]
    names+=["ScalarProcess.Blocks."+b.stem for b in blocks]
    names+=["ScalarProcess.Stages","ScalarProcess.Result","ScalarProcess.Audit"]
    def replay(name):
        run(["leanchecker","-v",name])
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        list(pool.map(replay,names))

if __name__=="__main__":
    main()
