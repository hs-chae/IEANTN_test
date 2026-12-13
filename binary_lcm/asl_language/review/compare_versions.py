#!/usr/bin/env python3
"""Audit the source parentage and release/development identity of the consumed ACL2 clauses."""
import argparse
import csv
from dataclasses import dataclass
import hashlib
from pathlib import Path
import re
import subprocess

RELEASE = '66820445b78246a5c3672c798b8297dd612d1687'
DEVELOPMENT = '6ec92b062e4fccd1e38317fe87ac90fc92fdab6b'
LEX = re.compile(r'\s+|;[^\n]*|"(?:\\.|[^"\\])*"|\(|\)|[^\s();"\n]+', re.S)

@dataclass(frozen=True)
class Form:
    value: str | tuple
    line: int

    def atoms(self):
        if isinstance(self.value,str):
            return [self.value]
        return ['(', *(v for child in self.value for v in child.atoms()), ')']

    def head(self):
        return self.value[0].value if isinstance(self.value,tuple) and self.value else None

def forms(src):
    if '#|' in src or '#\\(' in src or '#\\)' in src:
        raise ValueError('unsupported ACL2 reader syntax')
    out,stack=[],[]
    line,end=1,0
    for m in LEX.finditer(src):
        assert end==m.start(), 'unlexed characters'
        end=m.end()
        token=m[0]
        start=line
        line+=token.count('\n')
        if token.isspace() or token.startswith(';'):
            continue
        if token=='(':
            stack.append((start,[]))
        elif token==')':
            begin,children=stack.pop()
            (stack[-1][1] if stack else out).append(Form(tuple(children),begin))
        else:
            (stack[-1][1] if stack else out).append(Form(token,start))
    assert end==len(src) and not stack
    return out

def definitions(form,heads):
    if isinstance(form.value,str):
        return
    if form.head() in heads:
        yield form
    for child in form.value:
        yield from definitions(child,heads)

def one(xs):
    result=list(xs)
    if len(result)!=1:
        raise ValueError(f'expected one matching ACL2 form, got {len(result)}')
    return result[0]

def get_def(tree,name):
    return one(n for top in tree for n in definitions(top,{'define','defmacro','acl2::def-b*-binder'})
               if n.value[1].value == name)

def body(node):
    return one(c for c in node.value if c.head()=='b*')

def direct_tag(node,tag):
    cs=node.value
    return one(cs[k+1] for k in range(len(cs)-1) if cs[k].value==tag)

def views(herd, revision):
    def tree(path):
        data=subprocess.check_output(['git','-C',str(herd),'show',f'{revision}:acl2/asl/{path}.lisp'])
        return forms(data.decode())
    interp=tree('interp')
    ops=tree('operators')
    statement=body(get_def(interp,'eval_stmt'))
    dispatch=one(c for c in statement.value if c.head()=='stmt_desc-case')
    assert dispatch.value[1].value=='s'
    found={name:direct_tag(dispatch,':s_'+name) for name in ['pass','seq','cond','return','for']}
    for name in ['push_scope','pop_scope','eval_block']:
        found[name]=body(get_def(interp,name))
    found['stmt binder evs']=get_def(interp,'evs')
    found['evtailcall']=get_def(interp,'evtailcall')
    found['eval_binop']=get_def(ops,'eval_binop')
    found['eval_primitive']=get_def(interp,'eval_primitive')
    found['slices_sub']=get_def(interp,'slices_sub')
    # DDI rules are separate ASLSpec declarations, scoped to eval_expr. Compare
    # full case text including nested outcomes in each pinned edition.
    spec=subprocess.check_output(['git','-C',str(herd),'show',f'{revision}:asllib/doc/asl.spec']).decode()
    start=spec.index('semantics relation eval_expr(')
    stop=spec.index('\nrender rule',start)
    for label in ['Binop','ECond']:
        start_case=spec.index('\n  case '+label+' {',start,stop)+1
        end_case=spec.index('\n  }',start_case,stop)+4
        case=spec[start_case:end_case]
        found['DDI eval_expr '+label]=Form(tuple(Form(t,0) for t in case.split()),
                                            spec.count('\n',0,start_case)+1)
    return found

def fingerprint(node):
    return hashlib.sha256('\0'.join(node.atoms()).encode()).hexdigest()

def run(herd,out):
    rel=views(herd,RELEASE)
    dev=views(herd,DEVELOPMENT)
    rows=[]
    for name in rel:
        a,b=rel[name],dev[name]
        rows.append(dict(rule=name,eac1_line=a.line,development_line=b.line,
                         identical_token_tree=a.atoms()==b.atoms(),eac1_tokens_sha256=fingerprint(a),
                         development_tokens_sha256=fingerprint(b)))
    # Discriminate a change of returned value/branch from an error message's wording.
    a=rel['cond'].atoms()
    b=[t.replace('Non-boolean test result in s_cond','Non-boolean test result')
       for t in dev['cond'].atoms()]
    if a!=b:
        raise ValueError('SCond release/development delta exceeds the verified diagnostic change')
    with out.open('w',newline='') as f:
        w=csv.DictWriter(f,rows[0].keys(),lineterminator='\n')
        w.writeheader(); w.writerows(rows)
    print(f'{sum(row["identical_token_tree"] for row in rows)}/{len(rows)} inspected ACL2/DDI rule forms identical across the two pins')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('herd', type=Path)
    p.add_argument('--out',type=Path,default=Path(__file__).with_name('acl2-versions.csv'))
    a=p.parse_args()
    run(a.herd,a.out)
