#!/usr/bin/env python3
"""Read declaration headers and type identifiers at the same physical census positions."""
from collections import Counter
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import xml.etree.ElementTree as ET

from inventory import returns, sha


def header(lines, start):
    j = start - 2
    while j>=0 and (not lines[j].strip() or lines[j][0].isspace() or lines[j].startswith('//')): j -= 1
    if j<0: raise ValueError(lines[start-1])
    chunks = [lines[j].split('//')[0].strip()]
    while True:
        text = ' '.join(chunks)
        if text.count('(')==text.count(')') and text.count('[')==text.count(']'): return text
        j += 1
        chunks.append(lines[j].split('//')[0].strip())


def main(archive,parser,prelude,out):
    with (out/'sites.tsv').open() as f: sites=list(csv.DictReader(f,delimiter='\t'))
    files = {r['file'] for r in sites}; collected={}; ids=set()
    with tarfile.open(archive) as tar:
        for entry in tar:
            if entry.name not in files: continue
            for i,section in enumerate(ET.fromstring(tar.extractfile(entry).read()).iter('pstext')):
                src=''.join(section.itertext()); lines=src.splitlines()
                ids.update(re.findall(r'^\s*(?:type|enumeration|__builtin type)\s+(?:AArch(?:32|64)\.)?([A-Za-z_][A-Za-z0-9_]*)',src,re.M))
                for line,col,text in returns(src):
                    collected[entry.name,i,line,col]=(header(lines,line),sha(text.encode()))
    typename=out/'source-type-names.txt'; typename.write_text(''.join(name+'\n' for name in sorted(ids)))
    decls=[]
    for row in sites:
        h,statement = collected[row['file'],int(row['section_ordinal']),int(row['line']),int(row['column'])]
        if statement!=row['statement_sha256']: raise ValueError(row)
        decls.append(h)
    run=subprocess.run([parser,prelude,typename],input=''.join(h+'\n' for h in decls),text=True,check=True,capture_output=True)
    kinds=run.stdout.splitlines(); counts=Counter(); codes=[]
    valid={'procedure':'p','function':'f','variable setter':'v','array setter':'a','variable getter':'V','array getter':'A','unit function':'u'}
    with (out/'declarations.tsv').open('w') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n'); w.writerow(['site_index','header','original_declaration_ast','statement_ast'])
        for i,(row,decl,kind) in enumerate(zip(sites,decls,kinds,strict=True)):
            if kind not in valid or (kind in {'procedure','array setter','variable setter'}) != (row['slices_ast']=='void'): raise ValueError((row,decl,kind))
            w.writerow((i,decl,kind,row['slices_ast'])); counts[kind]+=1; codes.append(valid[kind]);
    return {'source_type_identifiers':len(ids),'source_type_identifiers_sha256':sha(typename.read_bytes()),
        'declaration_kinds':dict(sorted(counts.items())),'declarations_sha256':sha((out/'declarations.tsv').read_bytes()),
        'parser_companion_body':'return;','all_bare_in_procedures_or_setters':True}

if __name__=='__main__': print(json.dumps(main(*map(Path,sys.argv[1:])),indent=2))
