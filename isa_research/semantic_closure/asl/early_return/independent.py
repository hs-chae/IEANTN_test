#!/usr/bin/env python3
"""Build published EAC1 ASL0 parser and join its raw AST to every original return."""
import csv
import hashlib
import json
from collections import Counter
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import xml.etree.ElementTree as ET

from inventory import returns

PIN='66820445b78246a5c3672c798b8297dd612d1687'
HERE=Path(__file__).resolve().parent

def compare(herd,archive,legacy,out):
    work=out/'independent'; work.mkdir(parents=True,exist_ok=True)
    tarpath=work/'source.tar'
    with tarpath.open('wb') as stream: subprocess.run(['git','-C',herd,'archive',PIN,'asllib'],stdout=stream,check=True)
    with tarfile.open(tarpath) as tar: tar.extractall(work,filter='data')
    src=work/'asllib'
    subprocess.run(['dune','build','-j','2','--root','.','./aslref.exe'],cwd=src,check=True,capture_output=True)
    build=src/'_build/default'
    shutil.copyfile(HERE/'eac_parser.ml',work/'classify.ml')
    subprocess.run(['ocamlfind','ocamlopt','-I',build/'.asllib.objs/native','-I',build/'.asllib.objs/byte','-I',build,
        '-package','zarith,menhirLib','-linkpkg',build/'asllib.cmxa','classify.ml','-o','eac-classify'],cwd=work,check=True,capture_output=True)
    with (out/'sites.tsv').open() as f: sites=list(csv.DictReader(f,delimiter='\t'))
    files={r['file'] for r in sites}; statements={}
    with tarfile.open(archive) as tar:
        for member in tar:
            if member.name not in files: continue
            for i,section in enumerate(ET.fromstring(tar.extractfile(member).read()).iter('pstext')):
                for line,col,s in returns(''.join(section.itertext())): statements[member.name,i,line,col]=s
    texts=[statements[r['file'],int(r['section_ordinal']),int(r['line']),int(r['column'])] for r in sites]
    controls=['return;','return 1;','return ();','return (x);','return (x,y);','return ((x,y));','return (x,);',
              'return _R[n]<width-1:0>;','return _R[n][width-1:0];']
    def parse(cmd,texts):
        r=subprocess.run(cmd,input='\n'.join(texts)+'\n',text=True,capture_output=True,check=True)
        if r.stderr or len(r.stdout.splitlines())!=len(texts): raise ValueError((r.stderr[:100],len(texts)))
        return r.stdout.splitlines()
    real=parse([work/'eac-classify'],texts+controls); checked,extra=real[:len(texts)],real[len(texts):]
    hist=parse([out/'native/return-parser',legacy/'prelude.asl'],controls)
    with (out/'declarations.tsv').open() as f: decls=list(csv.DictReader(f,delimiter='\t'))
    headers=[d['header'] for d in decls]
    published_slots=parse([work/'eac-classify','decl'],headers+['() UnitBare()'])
    orig_unit=parse([out/'native/return-parser',legacy/'prelude.asl',out/'source-type-names.txt'],['() UnitBare()'])[0]
    slots=Counter()
    counts=Counter()
    with (out/'independent.tsv').open('w') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['site_index','statement_sha256','raw_EAC1_AST','raw_EAC1_declaration'])
        for i,(s,r,k) in enumerate(zip(texts,sites,checked,strict=True)):
            if r['statement_sha256']!=hashlib.sha256(s.encode()).hexdigest() or k!=r['slices_ast']: raise ValueError((s,r,k))
            d=decls[i]['original_declaration_ast']; slot=published_slots[i]
            if d.split()[-1]!=slot or int(decls[i]['site_index'])!=i:raise ValueError((d,slot))
            slots[d,slot]+=1
            w.writerow([i,r['statement_sha256'],k,slot]);counts[(r['raw_ast'],k)]+=1
    return dict(commit=PIN,raw_sites=len(sites),eac1_rejections=checked.count('parser-error'),
        historical_raw_pairs={a+' -> '+b:n for (a,b),n in sorted(counts.items())},
        source_declarations={a+' -> '+b:n for (a,b),n in sorted(slots.items())},
        empty_result_header={'historical':orig_unit,'eac1':published_slots[-1]},
        independent_tsv_sha256=hashlib.sha256((out/'independent.tsv').read_bytes()).hexdigest(),
        parser_controls=[dict(source=s,historical=h,eac1=e) for s,h,e in zip(controls,hist,extra,strict=True)])

if __name__=='__main__': print(json.dumps(compare(*[Path(x).resolve() for x in sys.argv[1:]]),indent=2))
