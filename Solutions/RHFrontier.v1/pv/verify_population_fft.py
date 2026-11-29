#!/usr/bin/env python3
# Copyright (c) 2026 IEANTN contributors. Apache-2.0; see LICENSE.
"""Strict independent receipt review of a complete new-input integer FFT replay.
This does not certify a real norm or source-first program verification.
"""
import argparse,hashlib,json,os,re,tempfile
from pathlib import Path

def need(ok,message):
    if not ok:raise ValueError(message)
def sha(p):
    need(p.is_file()and not p.is_symlink(),'missing or aliased artifact '+str(p))
    return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p):
    def pairs(rows):
        result={}
        for key,value in rows:
            need(key not in result,'duplicate JSON key '+key);result[key]=value
        return result
    def bad_constant(value):raise ValueError('nonfinite JSON '+value)
    return json.loads(p.read_bytes(),object_pairs_hook=pairs,parse_constant=bad_constant)
def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--run',type=Path,required=True)
    ap.add_argument('--out',type=Path,required=True)
    a=ap.parse_args();need(not os.path.lexists(a.out),'fresh output required')
    plan=load(a.run/'PLAN.json');result=load(a.run/'RESULT.json')
    candidate=load(a.run/'CANDIDATE.json');axes=load(a.run/'AXIOM_AUDIT.json')
    need(result['status']=='PASS_COMPLETE_INTEGER_FFT_TRACE_AND_LITERAL_OUTPUT_NOT_SOURCE_PV','wrong result status')
    need(result['stages']==17 and result['N']==131072 and result['modules']==43,'wrong complete numerical scope')
    need(result['norm_numerator']==1681334247971481075 and result['OOM_kills']==0,'wrong literal integer result or OOM')
    need(sha(a.run/'PLAN.json')==result['plan_sha256'],'plan changed')
    need(candidate==plan['candidate']and sha(a.run/'CANDIDATE.json')==plan['candidate_plan_sha256'],'candidate identity')
    need(candidate['namespace']=='PopulationForest17'and candidate['input_sha256']=='6e7c04219ac7a9efd9dc0e9f1d9852d74c18388f6e11ad272c057106ad4bc110','wrong new input')
    need(sha(a.run/'driver.executed.py')==plan['driver_sha256'],'executed verifier changed')
    need(sha(a.run/'producer.executed.py')==candidate['producer_sha256'],'executed proposer changed')
    sources=plan['sources'];need(len({row['file']for row in sources})==len(sources),'duplicate source record')
    for row in sources:
        name=row['file'];need(Path(name).name==name,'source traversal')
        need(sha(a.run/'sources'/name)==row['sha256'],'frozen source changed '+name)
    modules={row['file'][:-5]for row in sources if row['file'].endswith('.lean')}
    need(len(modules)==43,'incomplete source module set')
    receipts={p.name[:-14]:p for p in a.run.glob('*.COMPILED.json')}
    need(set(receipts)==modules,'missing or extra compiler receipt')
    by_source={row['file']:row for row in sources};object_rows=load(a.run/'OBJECTS.json')
    need(len(object_rows)==43 and {row['file']for row in object_rows}=={m+'.olean'for m in modules},'exact object inventory')
    for row in object_rows:
        need(Path(row['file']).name==row['file']and row['file'].endswith('.olean'),'object traversal/type')
        need(sha(a.run/'objects'/row['file'])==row['sha256'],'object changed')
    for module,p in receipts.items():
        receipt=load(p);need(receipt['module']==module and receipt['returncode']==0,'compiler failed')
        need(receipt['source_sha256']==by_source[module+'.lean']['sha256'],'compiler/source association')
        for suffix in ['stdout','stderr','time']:
            need(sha(a.run/(module+'.'+suffix))==receipt[suffix+'_sha256'],'compiler evidence changed')
        text=(a.run/(module+'.stdout')).read_text()+'\n'+(a.run/(module+'.stderr')).read_text()
        need(re.search(r'PANIC|error(?:\([^)]*\))?:|sorryAx',text,re.I)is None,'bad compiler diagnostic')
    need(axes['status']=='PASS'and len(axes['roots'])==36,'incomplete axiom census')
    need(len({row['root']for row in axes['roots']})==36,'duplicate axiom root')
    need(all(set(row['axioms'])<={'propext','Classical.choice','Quot.sound'}for row in axes['roots']),'unverified axiom')
    expected={'PopulationForestTablesCheck':['global_twiddle_trace']+[f'decimation{s:02}'for s in range(1,17)],'PopulationForestFinal':['complete_execution','numerator_checked']}
    expected.update({f'PopulationForestCheck{s:02}':[f'layer{s:02}_trace']for s in range(1,18)})
    independent=[]
    for module,names in expected.items():
        text=(a.run/(module+'.stdout')).read_text()
        for name in names:
            root='PopulationForest17.'+name
            matches=re.findall(r"'"+re.escape(root)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text)
            need(len(matches)==1,'missing/duplicate actual printed axiom audit '+root)
            actual=sorted(x.strip()for x in matches[0].split(',')if x.strip())
            need(set(actual)<={'propext','Classical.choice','Quot.sound'},'unverified printed axiom')
            independent.append(dict(root=root,axioms=actual))
    need(independent==axes['roots'],'axiom receipt differs from actual compiler output')
    receipt=dict(status='PASS_STRICT_COMPLETE_NEW_INPUT_INTEGER_FFT_REVIEW_NOT_SOURCE_PV',N=131072,modules=43,audited_roots=36,driver_sha256=sha(Path(__file__)),result_sha256=sha(a.run/'RESULT.json'),plan_sha256=sha(a.run/'PLAN.json'),source_first_PV=False,real_norm_bound=False)
    a.out.parent.mkdir(parents=True,exist_ok=True);fd,name=tempfile.mkstemp(prefix='.fft-review-',dir=a.out.parent)
    try:
        with os.fdopen(fd,'w')as f:json.dump(receipt,f,indent=2,allow_nan=False);f.write('\n');f.flush();os.fsync(f.fileno())
        os.link(name,a.out)
    finally:Path(name).unlink()
    print(receipt['status'])
if __name__=='__main__':main()
