#!/usr/bin/env python3
"""Build a return-dispatch counter and compare its complete native test receipts."""
from collections import Counter
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import runpy
import shutil
import subprocess
import sys
import xml.etree.ElementTree as ET

HERE = Path(__file__).resolve().parent
PIN = "5565e7c78abb72a317940aafdd18b6be845b6640"


def build(interp, out, env):
    old = interp / "_build"
    for pattern in ("*.cmx", "*.cmi", "*.o","asli.ml","eval.ml"):
        for p in old.glob(pattern):
            shutil.copyfile(p,out/p.name)
    for module in ("asli.ml","eval.ml"):
        expected = subprocess.check_output(["git","-C",interp,"show",f"{PIN}:{module}"])
        if (out/module).read_bytes() != expected:
            raise ValueError(module)
    source = out/"eval.ml"
    value = source.read_text()
    def once(before,after):
        nonlocal value
        if value.count(before)!=1: raise ValueError(before)
        value=value.replace(before,after)
    target="let rec eval_exprs (loc: l)"
    once(target,'''let record_return loc kind =
    match Sys.getenv_opt "ASL_RETURN_TRACE" with
    | None -> ()
    | Some file ->
        let chan = open_out_gen [Open_creat; Open_append; Open_text] 0o600 file in
        Printf.fprintf chan "%s\\t%s\\n" kind (AST.pp_loc loc);
        close_out chan

'''+target)
    before = "| Stmt_FunReturn(e, loc) ->\n"
    once(before,before+'            record_return loc (match e with Expr_Tuple xs -> "tuple:" ^ string_of_int (List.length xs) | _ -> "one");\n')
    before = "| Stmt_ProcReturn(loc) ->\n"
    once(before,before+'            record_return loc "void";\n')
    source.write_text(value)
    common=["-thread","-g","-package","linenoise,zarith,z3,pprint"]
    modules="asl_ast asl_parser asl_parser_pp visitor asl_visitor utils asl_utils primops tcheck value eval lexer lexersupport asli".split()
    for cmd in [["-c","-safe-string",*common,f] for f in ["eval.ml","asli.ml"]]+[
            ["-linkpkg",*common,*[m+".cmx" for m in modules],"-o","traced.native"]]:
        subprocess.run(["ocamlfind","ocamlopt",*cmd],cwd=out,env=env,check=True,capture_output=True)
    shutil.copyfile(HERE/"parser.ml",out/"return_parser.ml")
    subprocess.run(["ocamlfind","ocamlopt","-I",str(old),"-package","pprint","-linkpkg",
                    *[str(old/(s+".cmx")) for s in ["asl_ast","asl_parser","lexer","lexersupport"]],
                    "return_parser.ml","-o","return-parser"],cwd=out,env=env,check=True,capture_output=True)
    return out/"traced.native"


def normalized(s):
    return "".join(s.split("//")[0].split()).replace("<","[").replace(">","]").replace("until!blocktranslate;","untilblocktranslate;")


def line_map(src,sections):
    added={"bits(52)baseaddress;","bits(52)outputaddress;","result.descupdate.AF=FALSE;","result.descupdate.AP=FALSE;"}
    index=[(i,normalized(t)) for i,t in enumerate(src,1) if normalized(t) and normalized(t) not in added]
    result={}
    for name,rows in sections.values():
        original=[(i,normalized(t)) for i,t in enumerate(rows,1) if normalized(t)]
        for j,(_,tag) in enumerate(index):
            if tag!=original[0][1]: continue
            part=index[j:j+len(original)]
            if [x[1] for x in part]!=[x[1] for x in original]: continue
            for (generated,_),(line,_) in zip(part,original,strict=True):
                result[generated]=(name,line)
    return result


def inspect(trials, official, xml, interp):
    root=ET.parse(xml)
    sections={}
    for p in root.iter("ps"):
        name=p.get("name","")
        if name.split("/")[-1] in official:
            sections[name.split("/")[-1]]=(name,"".join(p.find("pstext").itertext()).splitlines())
    if set(sections)!=official: raise ValueError(official-set(sections))
    prelude=(interp/"prelude.asl").read_text().splitlines()
    sites=Counter()
    for src,counts in trials:
        mapped=line_map(src,sections)
        for location,n in counts.items():
            form,loc=location.split("\t")
            parsed=re.fullmatch(r'file "(.*?)" line (\d+) char (\d+) - line (\d+) char (\d+)',loc)
            if not parsed: raise ValueError(location)
            file,first,*_=parsed.groups(); i=int(first)
            if file=="$PROGRAM" and i in mapped:
                section,line=mapped[i];group="Arm XML"
            elif file=="$PROGRAM" or file=="prelude.asl":
                rows=src if file=="$PROGRAM" else prelude
                if not re.search(r'\breturn\b',rows[i-1]): raise ValueError(rows[i-1])
                j=i-1
                while j>=0 and (not rows[j].strip() or rows[j][0].isspace() or rows[j].startswith("//")): j-=1
                if j<0: raise ValueError(i)
                section=rows[j].strip();line=i-j;group="supplied PE or test driver" if file=="$PROGRAM" else "ASLi prelude"
            else:
                raise ValueError(("unaccounted input",file))
            sites[group,section,line,form]+=n
    return [{"origin":g,"section":s,"line_in_section":l,"form":f,"evaluations":n}
            for (g,s,l,f),n in sorted(sites.items())]


def main():
    p=argparse.ArgumentParser()
    for name in ("interpreter","xml","out"):p.add_argument(name,type=lambda x:Path(x).resolve())
    a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    binary=build(a.interpreter,a.out,os.environ.copy())
    suite=HERE.parent/"evidence/walker/replay.py"
    trials=[]
    native=subprocess.run
    def monitored(cmd,*args,**kw):
        if str(cmd[0])==str(a.interpreter/"asli"):
            file=Path(cmd[1]);text=file.read_text();trace=a.out/"current.trace"
            trace.unlink(missing_ok=True)
            kw["env"]={**os.environ,"ASL_RETURN_TRACE":str(trace)}
            result=native([binary,*cmd[1:]],*args,**kw)
            counts=Counter()
            if trace.exists():
                with trace.open() as f:
                    for line in f: counts[line.strip().replace(str(file),"$PROGRAM")]+=1
            trials.append((text.splitlines(),counts))
            return result
        return native(cmd,*args,**kw)
    import contextlib
    import io
    output=io.StringIO();saved=sys.argv
    try:
        sys.argv=[str(suite),str(a.xml),str(a.interpreter)]
        subprocess.run=monitored
        with contextlib.redirect_stdout(output):runpy.run_path(str(suite),run_name="__main__")
    finally:
        sys.argv=saved
        subprocess.run=native
    ref=(suite.parent/"native.json").read_bytes()
    if output.getvalue().encode()!=ref: raise ValueError("monitored and unmodified native receipts differ")
    data=json.loads(ref)
    keys=["original_types","original_fault_functions","complete_cache_and_access_declarations","original_stage_functions","original_feature_helpers"]
    names={n for k in keys for n in data[k]}
    sites=inspect(trials,names|{"AArch64.TranslationTableWalk","ArchVersion","HasArchVersion","HaveAnyAArch32","HaveEL"},a.xml,a.interpreter)
    counts=Counter()
    for row in sites: counts[row['origin']]+=row['evaluations']
    print(json.dumps({"native_receipt_sha256":hashlib.sha256(ref).hexdigest(),"evaluation_counts":dict(sorted(counts.items())),
                    "return_sites":sites},indent=2))

if __name__=="__main__":main()
