#!/usr/bin/env python3
"""Load selected ACL2 S-expressions from one pinned Git blob. No ASL operations are evaluated here."""
from pathlib import Path
import argparse
from prepare_arithmetic import lisp_chunks
import json
import re
import subprocess

REV = '6ec92b062e4fccd1e38317fe87ac90fc92fdab6b'
PATH = 'acl2/asl/interp.lisp'
TOKEN = re.compile(r';[^\n]*|"(?:\\.|[^"\\])*"|[()]|[^()\s";]+')

def tokens(src):
    return [m[0] for m in TOKEN.finditer(src) if not m[0].startswith(';')]

def first_tree(words, start):
    depth = 0
    for i in range(start,len(words)):
        depth += (words[i]=='(') - (words[i]==')')
        if depth==0:
            return words[start:i+1]
    raise ValueError('unclosed ACL2 input')

def definition(words, command, symbol):
    found=[i for i in range(len(words)-2) if words[i:i+3]==['(',command,symbol]]
    if len(found)!=1:
        raise ValueError((symbol,found))
    return first_tree(words,found[0])

def tagged(words, tag):
    at=[i for i,x in enumerate(words) if x==tag]
    if len(at)!=1:
        raise ValueError((tag,at))
    return first_tree(words,at[0]+1)

def body(words):
    # The executable b* is the first top-level (b* ...) after :returns/measure.
    depth=0
    for i,w in enumerate(words):
        if depth==1 and words[i:i+2]==['(','b*']:
            return first_tree(words,i)
        depth+=(w=='(')-(w==')')
    raise ValueError('no executable body')

def generate(herd,out):
    src=subprocess.check_output(['git','-C',herd,'show',f'{REV}:{PATH}'])
    source=src.decode()
    locations=[m for m in TOKEN.finditer(source) if not m[0].startswith(';')]
    words=[m[0] for m in locations]
    stmt=definition(words,'define','eval_stmt')
    cases={k:tagged(stmt,':s_'+k) for k in ('pass','seq','cond')}
    cases.update(block=body(definition(words,'define','eval_block')),
                 push=body(definition(words,'define','push_scope')),
                 pop=body(definition(words,'define','pop_scope')))
    evs=definition(words,'acl2::def-b*-binder','evs')
    cases['bindSeq']=evs[evs.index(':body')+1:-1]
    cases['tailcall']=definition(words,'defmacro','evtailcall')
    out.parent.mkdir(exist_ok=True,parents=True)
    file=['import ASLLang.ArithmeticReader','-- Selected complete logical bodies/arms, obtained from the pinned ACL2 source.',
          'namespace BinaryLCM.LanguageReference.ControlInput','open BinaryLCM.LanguageReference.Arithmetic','set_option maxRecDepth 64000','set_option maxHeartbeats 10000000']
    for k,cmd,ident in [('stmt','define','eval_stmt'), ('block','define','eval_block'),
                        ('push','define','push_scope'), ('pop','define','pop_scope'),
                        ('binder','acl2::def-b*-binder','evs'), ('tail','defmacro','evtailcall')]:
        members=definition(words,cmd,ident)
        at=next(i for i in range(len(words)-2) if words[i:i+3]==['(',cmd,ident])
        raw=source[locations[at].start():locations[at+len(members)-1].end()]
        chunks=lisp_chunks(raw+'\n')
        names=[]
        for i,(segment,ws) in enumerate(chunks):
            name=k+'Line'+str(i)
            names.append(name)
            file.append(f'private def {name} : SExpr.Chunk := ⟨{json.dumps(segment)}, {json.dumps(ws)}, by decide +kernel⟩')
        file.append('def '+k+'Definition : List SExpr.Chunk := ['+', '.join(names)+']')
    for k,v in cases.items():
        file += ['def '+k+'Words : List String := ['+',\n'.join(json.dumps(w) for w in v)+']']
    out.write_text('\n'.join(file+['end BinaryLCM.LanguageReference.ControlInput','']))
    return cases

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--herd',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True)
    a=p.parse_args()
    for k,v in generate(a.herd,a.out).items(): print(k,len(v))
