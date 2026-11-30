#!/usr/bin/env python3
"""Fresh scoped Lean build; generic library caches only, no application object fallback."""
import argparse,hashlib,json,os,re,subprocess,time
from pathlib import Path

def need(ok,message):
    if not ok:raise ValueError(message)
def sha(p):
    h=hashlib.sha256()
    with p.open("rb")as f:
        for block in iter(lambda:f.read(1048576),b""):h.update(block)
    return h.hexdigest()
def atomic_json(p,value):
    tmp=p.with_suffix(p.suffix+".tmp")
    with tmp.open("x")as f:
        json.dump(value,f,indent=2);f.write("\n");f.flush();os.fsync(f.fileno())
    os.replace(tmp,p)
def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument("--repository",type=Path,required=True)
    ap.add_argument("--context",type=Path,required=True)
    ap.add_argument("--workspace",type=Path,required=True)
    ap.add_argument("--module",action="append",required=True)
    a=ap.parse_args();repo=a.repository.resolve();ctx=json.loads(a.context.read_text());compiler=Path(ctx["compiler"])
    need(sha(compiler)==ctx["compiler_sha256"],"compiler hash differs")
    objects=a.workspace/"objects";logs=a.workspace/"logs"
    need(not (a.workspace/"PLAN.json").exists(),"fresh scoped namespace required")
    objects.mkdir(parents=True,exist_ok=False);logs.mkdir()
    flat={"A04SignedTheta":repo/"Solutions/RHFrontier.v1/pnt/accepted/a04/A04SignedTheta.lean"}
    for p in (repo/"Solutions/ButheRepair.v1/analytic").rglob("*.lean"):
        need(p.stem not in flat, "duplicate flat module name: " + p.stem)
        flat[p.stem]=p
    state={};plan=[]
    def visit(module):
        if module.startswith(("Mathlib","Lean","Std","Init","Aesop","Qq","Batteries","Plausible","ProofWidgets")):return
        need("Challenge"not in module,"challenge must not enter proof closure")
        if state.get(module)==2:return
        need(state.get(module)!=1,"import cycle")
        state[module]=1
        if module.startswith("IEANTN."):p=repo/(module.replace(".","/")+".lean")
        elif module.startswith("RamanujanPV."):p=repo/"Solutions/RamanujanSourcePV.v1"/(module.replace(".","/")+".lean")
        elif module.startswith("LCMSourcePV."):p=repo/"Solutions/RamanujanSourcePV.v1"/(module.replace(".","/")+".lean")
        elif module=="WitnessCGrammar":p=repo/"Solutions/RamanujanSourcePV.v1/WitnessCGrammar.lean"
        else:p=flat.get(module)
        need(p is not None and p.is_file(),"unmapped module "+module)
        text=p.read_text();imports=[]
        for line in text.splitlines():
            m=re.fullmatch(r"import\s+([A-Za-z0-9_. ]+)\s*",line)
            if m:imports.extend(m.group(1).split())
        for child in imports:visit(child)
        plan.append({"module":module,"source":str(p),"sha256":sha(p),"imports":imports});state[module]=2
    for module in a.module:visit(module)
    need(all(state.get(module)==2 for module in a.module),"every requested root must be rebuilt")
    need(bool(plan),"empty proof build is not a completed reproduction")
    atomic_json(a.workspace/"PLAN.json",{"sources":plan,"roots":a.module,"generic_context_sha256":sha(a.context),"runner_sha256":sha(Path(__file__)),"inherited_application_objects":False})
    env=dict(os.environ,LEAN_PATH=str(objects)+":"+ctx["generic_lean_path"]);rows=[];started=time.monotonic()
    for item in plan:
        module=item["module"];p=Path(item["source"]);need(sha(p)==item["sha256"],"source changed before compilation")
        obj=objects/(module.replace(".","/")+".olean");obj.parent.mkdir(parents=True,exist_ok=True)
        prefix=logs/module
        argv=["/usr/bin/time","-v","-o",str(prefix)+".time",str(compiler),"-j1","--root="+str(repo if module.startswith("IEANTN.")else repo/"Solutions/RamanujanSourcePV.v1" if module.startswith("RamanujanPV.")else repo/"Solutions/RamanujanSourcePV.v1" if module.startswith("LCMSourcePV.")else p.parent),"-o",str(obj),str(p)]
        t=time.monotonic()
        with Path(str(prefix)+".stdout").open("wb")as out,Path(str(prefix)+".stderr").open("wb")as err:cp=subprocess.run(argv,cwd=repo,env=env,stdout=out,stderr=err)
        need(sha(p)==item["sha256"],"source changed during compilation")
        row={**item,"argv":argv,"returncode":cp.returncode,"elapsed_seconds":time.monotonic()-t,"object_sha256":sha(obj)if obj.exists()else None,"stdout_sha256":sha(Path(str(prefix)+".stdout")),"stderr_sha256":sha(Path(str(prefix)+".stderr"))};rows.append(row)
        atomic_json(a.workspace/"PROGRESS.json",{"completed":len(rows),"total":len(plan),"rows":rows})
        if cp.returncode:raise SystemExit(cp.returncode)
        diagnostics=Path(str(prefix)+".stdout").read_text()+Path(str(prefix)+".stderr").read_text()
        need(not re.search(r"PANIC|error(?:\([^)]*\))?:|sorryAx|declaration uses ['`]sorry",diagnostics),"compiler diagnostics rejected "+module)
        for group in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",diagnostics,re.S):
            need({name.strip() for name in group.split(",") if name.strip()} <= {"propext","Classical.choice","Quot.sound"},"nonstandard printed axiom in "+module)
    result={"status":"PASS_FRESH_SCOPED_LEAN_BUILD","elapsed_seconds":time.monotonic()-started,"roots":a.module,"compiler_sha256":ctx["compiler_sha256"],"generic_context_sha256":sha(a.context),"inherited_application_objects":False,"rows":rows}
    result["runner_sha256"]=sha(Path(__file__))
    atomic_json(a.workspace/"RESULT.json",result);print(json.dumps({"status":result["status"],"modules":len(rows),"elapsed_seconds":result["elapsed_seconds"]}))
if __name__=="__main__":main()
