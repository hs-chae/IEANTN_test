#!/usr/bin/env python3
"""Bind actual OCaml return dispatches to original numbered XML statements."""
import argparse
from collections import Counter, defaultdict
import csv
import hashlib
import json
from pathlib import Path
import subprocess
import xml.etree.ElementTree as ET

from inventory import returns

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
PINS = {
    'binary_lcm/image/primecover.elf': '00aa604ff00cb0f45ec7750281815900c9a4e76a9cbff04f5b35e93d402a1e1e',
    'isa_research/fp/inputs/fftw-output.elf': '91545fcab63699326eac336d0438198d7f77aa4957b12faceb0dd9e7acd3aa5d',
    'isa_research/fp/inputs/fftw-scalar.elf': '32ac33f10d6eb1017f633b911970224337fe1994146f5134237d8269b8aea9a1',
    'isa_research/fp/inputs/fftw-strict.elf': '999c76a20c92b8b509e21022c2558365d3b1eb02700d0af3eac5aa1e7756d004',
    'isa_research/fp/inputs/nu-folded.elf': 'f3dd10da9f2b35ac397c054154f26f8cb94a9f35a2c730c671250ee330059330',
    'isa_research/fp/inputs/nu-fenv-strict.elf': '407f71671ee3f170378d5a005dddb1e22020f19024960a9d71332104700090f9',
}
SHAPES = {'void':'b', 'one':'v', 'tuple:2':'p', 'tuple:3':'t', 'tuple:4':'q'}
CANONICAL = './ISA_A64_xml_v86A-2019-12/shared_pseudocode.xml'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def prelude_sites(prelude, parser):
    source = prelude.read_text()
    lines = source.splitlines()
    items = list(returns(source))
    kinds = subprocess.run([parser,prelude],input=''.join(stmt+'\n' for _,_,stmt in items),text=True,check=True,capture_output=True)
    sites = {}
    for (n,_,stmt),kind in zip(items,kinds.stdout.splitlines(),strict=True):
        j = n-1
        while j >= 0 and (not lines[j].strip() or lines[j][0].isspace() or lines[j].startswith('//')):
            j -= 1
        key = lines[j].strip(), n-j,kind
        if key in sites or kind not in SHAPES: raise ValueError(key)
        sites[key] = n,stmt
    return sites


def generate(xml, prelude, parser, out):
    for filename, expected in PINS.items():
        if digest(REPO / filename) != expected: raise ValueError(filename)
    root = ET.parse(xml)
    tags = {id(section):p.get('name') for p in root.iter('ps') for section in p.findall('pstext')}
    names = {i:tags[id(section)] for i,section in enumerate(root.iter('pstext'))}
    with (out/'sites.tsv').open() as source:
        rows = list(csv.DictReader(source,delimiter='\t'))
    lookup = defaultdict(list)
    for i,row in enumerate(rows):
        if row['file'] == CANONICAL:
            lookup[names[int(row['section_ordinal'])],int(row['line']),row['slices_ast']].append(i)
    pre = prelude_sites(prelude,parser)
    trace = json.loads((out/'native.json').read_text())['return_sites']
    counts = Counter()
    mappings = []
    used = set()
    for site in trace:
        key = site['section'],site['line_in_section'],site['form']
        origin = site['origin']
        if origin == 'Arm XML':
            [i] = lookup[key]
            if i in used: raise ValueError(i)
            used.add(i)
            mappings.append(dict(census_index=i,**site))
            counts[rows[i]['raw_ast']+' -> '+site['form']] += site['evaluations']
        elif origin == 'ASLi prelude':
            n,stmt = pre[key]
            mappings.append(dict(prelude_line=n,statement_sha256=hashlib.sha256(stmt.encode()).hexdigest(),**site))
        elif origin == 'supplied PE or test driver':
            mappings.append(site)
        else: raise ValueError(origin)
    with (out/'declarations.tsv').open() as d:
        declarations = list(csv.DictReader(d,delimiter='\t'))
    with (out/'independent.tsv').open() as f:
        independent = list(csv.DictReader(f,delimiter='\t'))
    if len(declarations) != len(rows) or len(independent) != len(rows): raise ValueError('source count')
    with (out/'objects/EarlyReturn/Inventory.lean').open('w') as fp:
        def put(s): print(s,file=fp)
        put('import EarlyReturn.Behavior\nnamespace EarlyReturn.Inventory')
        put('set_option maxRecDepth 60000\nset_option maxHeartbeats 40000000')
        put('inductive Shape | bare | single | tuple (arity : Nat) deriving DecidableEq, Inhabited')
        put('inductive Decl | proc | fun_ | varset | arrset | varget | arrget deriving DecidableEq, Inhabited')
        put('def Decl.hasReturn : Decl → Bool | .proc | .varset | .arrset => false | _ => true')
        put('structure Entry where\n  shape : Shape\n  rawAccepted : Bool\n  decl : Decl\n  publishedShape : Shape\n  publishedHasReturn : Bool\n  sameSlot : decl.hasReturn = publishedHasReturn\n  sameSyntax : shape = publishedShape\n  signature : decl.hasReturn = (shape != .bare)')
        put('instance : Inhabited Entry := ⟨⟨.bare,true,.proc,.bare,false,rfl,rfl,rfl⟩⟩')
        put('def tsvSHA : String := '+json.dumps(digest(out/'sites.tsv')))
        put('def independentSHA : String := '+json.dumps(digest(out/'independent.tsv')))
        put('def declarationsSHA : String := '+json.dumps(digest(out/'declarations.tsv')))
        spelling = {'void':'.bare','one':'.single','tuple:2':'.tuple 2','tuple:3':'.tuple 3','tuple:4':'.tuple 4'}
        tags = {'function':'fun_','procedure':'proc','variable setter':'varset','array setter':'arrset','variable getter':'varget','array getter':'arrget'}
        words = []
        defined = set()
        for r,d,other in zip(rows,declarations,independent,strict=True):
            if int(other['site_index']) != len(words) or other['statement_sha256'] != r['statement_sha256']: raise ValueError(other)
            if r['slices_ast'] != d['statement_ast'] or int(d['site_index']) != len(words): raise ValueError(d)
            decl=tags[d['original_declaration_ast']]; raw=r['raw_ast']==r['slices_ast']
            code=SHAPES[r['slices_ast']]+('' if raw else 'r')+'_'+decl
            if code not in defined:
                put(f'private def {code} : Entry := ⟨{spelling[r["slices_ast"]]},{str(raw).lower()},.{decl},{spelling[other["raw_EAC1_AST"]]},{str(other["raw_EAC1_declaration"] in {"function","getter"}).lower()},rfl,rfl,rfl⟩')
                defined.add(code)
            words.append(code)
        put('def entries : Array Entry := #[')
        for i in range(0,len(words),64): put('  '+','.join(words[i:i+64])+(',' if i+64<len(words) else ''))
        put(']\ntheorem size_eq : entries.size = 4520 := rfl')
        put('structure Seen where\n  index : Fin 4520\n  count : Nat\n  observed : Shape\n  checked : (entries[index.val]! ).shape = observed')
        for j,s in enumerate(s for s in mappings if 'census_index' in s):
            v=spelling[s['form']];put(f'private def seen{j} : Seen := ⟨{s["census_index"]},{s["evaluations"]},{v},rfl⟩')
        put('def reached : List Seen := ['+','.join('seen'+str(i) for i in range(len(used)))+']')
        put('theorem reached_totals : reached.length = 59 ∧ (reached.map Seen.count).sum = 272249 := by decide +kernel')
        put('end EarlyReturn.Inventory')
    return {'six_elf_sha256':PINS,'source_files':dict(sorted(Counter(r['file'] for r in rows).items())),
            'source_trace_raw_parse':dict(sorted(counts.items())),'prelude_return_positions':len(pre),
            'generated_lean_sha256':digest(out/'objects/EarlyReturn/Inventory.lean'),'mappings':mappings}


if __name__=='__main__':
    p=argparse.ArgumentParser()
    for name in ('xml','prelude','parser','out'): p.add_argument(name,type=Path)
    a=p.parse_args()
    print(json.dumps(generate(a.xml,a.prelude,a.parser,a.out),indent=2))
