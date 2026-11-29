#!/usr/bin/env python3
# Copyright (c) 2026 IEANTN contributors. Apache-2.0; see LICENSE.
# Authors: IEANTN RH frontier research team
"""Portable entry point for the three exact source-first numerical experiments.
This dispatches public pinned reproduction scripts; it never imports proof objects.
The parent campaign's later mathematical/canonical delta is a separate replay.
"""
import argparse,hashlib,json,os,subprocess,sys,time
from pathlib import Path
MANIFESTS={
 'moments':('MOMENT_SOURCE_MANIFEST.json','567ec0c218be96769c36a43b7bf77bb4ccbe57305b9c9c84d1aaeac7a2f39d8b'),
 'psi':('PSI_SOURCE_MANIFEST.json','6bc4f713977eba4bb07dc3316512d288699d52a79b3724d69c676b3c1b4f0a98'),
 'population-standalone':('POPULATION_STANDALONE_SOURCE_MANIFEST_v2.json','586ad2dd2184d4dc850307cd3dbab5fa98cb90a7b23183f123295baaf8148dac'),
 'population-updated':('POPULATION_UPDATED_ENVELOPE_SOURCE_MANIFEST_v2.json','99bd448c98355dcd79687167b40398c8309ab7475a843cb1116696da72bc8eb9')}
def need(ok,message):
    if not ok:raise ValueError(message)
def sha(p):
    need(p.is_file()and not p.is_symlink(),'missing or aliased input '+str(p));return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p):
    def pairs(rows):
        out={}
        for key,value in rows:
            need(key not in out,'duplicate JSON key '+key);out[key]=value
        return out
    def bad(value):raise ValueError('nonfinite JSON '+value)
    return json.loads(p.read_bytes(),object_pairs_hook=pairs,parse_constant=bad)
def publish(path,value):
    need(not os.path.lexists(path),'fresh receipt required');tmp=path.with_name('.'+path.name+'.pending');tmp.write_text(json.dumps(value,indent=2,allow_nan=False)+'\n');os.link(tmp,path);tmp.unlink()
def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--repository',type=Path,required=True)
    ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--context',type=Path,help='pinned generic context, required for preflight/proof/all')
    ap.add_argument('--experiment',choices=[*MANIFESTS,'all'],default='all')
    ap.add_argument('--mode',choices=['preflight','c','proof','all'],default='preflight')
    ap.add_argument('--workers',type=int,default=2)
    a=ap.parse_args();root=a.repository.resolve();pv=root/'Solutions/RHFrontier.v1/pv';need(pv.is_dir(),'repository lacks RHFrontier source');need(1<=a.workers<=12,'one to twelve workers required');need(not os.path.lexists(a.out),'fresh output required')
    if a.mode!='c':need(a.context is not None and a.context.is_file(),'generic context required for this mode')
    selected=list(MANIFESTS)if a.experiment=='all'else[a.experiment];manifests={}
    for name in selected:
        filename,expected=MANIFESTS[name];path=pv/filename;need(sha(path)==expected,'locked manifest changed '+name);manifests[name]=load(path)
    a.out.mkdir(parents=True);started=time.monotonic();commands=[];results=[]
    def run(command,out,name):
        commands.append(command);res=subprocess.run(command,cwd=root);need(res.returncode==0,'child pipeline failed '+name);receipt=out/'RESULT.json';need(receipt.is_file(),'child receipt absent '+name);result=load(receipt)
        expected=('ACTUAL_C_FOUR_BUILDS_PASS_NOT_A_LEAN_PROOF'if a.mode=='c'else(('PREFLIGHT_SOURCE_IMPORT_INVENTORY_ONLY_NO_PROOF_ACCEPTANCE'if name.startswith('population')else'PREFLIGHT_ONLY_NO_PROOF_ACCEPTANCE')if a.mode=='preflight'else('PASS_COMPLETE_27_MODULE_SOURCE_COLD_MOMENTS_WITH_MATCHED_KERNEL_CONTROL'if name=='moments'else('PASS_COMPLETE_28MODULE_SOURCE_COLD_PSI_08033_AND_MATCHED_KERNEL_CONTROL'if name=='psi'else'PASS_COMPLETE_SELECTED_POPULATION_SOURCE_COLD_PROOF_CONE'))))
        need(result.get('status')==expected,'unexpected child acceptance status '+name);results.append({'experiment':name,'receipt':str(receipt.resolve()),'receipt_sha256':sha(receipt),'status':result['status']})
    try:
        for name in selected:
            if a.mode=='c':
                m=manifests[name]
                if name.startswith('population'):
                    source=pv/'population_fft_recursive_v3.c';expected='1681334247971481155';need(sha(source)=='d919c78855e4e917e8cd0017c5474ec2192e9ee3d62d83d4ffaf785e5483fc7a','changed population C source')
                else:source=root/m['C_source'];expected=m.get('C_expected_stdout','0').rstrip('\n');need(sha(source)==m['C_source_sha256'],'changed C source '+name)
                out=a.out/name;run([sys.executable,'-B',str(pv/'reproduce_c.py'),'--source',str(source),'--out',str(out),'--expected',expected],out,name);continue
            out=a.out/name
            if name in ['moments','psi']:
                command=[sys.executable,'-B',str(pv/('reproduce_moments.py'if name=='moments'else'reproduce_psi.py')),'--context',str(a.context.resolve()),'--out',str(out.resolve())]
            else:
                filename,expected=MANIFESTS[name];command=[sys.executable,'-B',str(pv/'reproduce_population_source_v2.py'),'--context',str(a.context.resolve()),'--manifest',str(pv/filename),'--manifest-sha256',expected,'--out',str(out.resolve()),'--workers',str(a.workers)]
                # Every clean population replay includes actual compiler/build/run association.
                if a.mode in ['proof','all']:command.append('--physical')
            if a.mode=='preflight':command.append('--preflight-only')
            run(command,out,name)
        publish(a.out/'RESULT.json',{'status':('PREFLIGHT_ONLY_NO_PROOF_ACCEPTANCE'if a.mode=='preflight'else('ACTUAL_C_EXECUTIONS_ONLY_NOT_PV_ACCEPTANCE'if a.mode=='c'else'PASS_SELECTED_PUBLIC_SOURCE_FIRST_REPRODUCTION_PIPELINES')),'mode':a.mode,'experiments':selected,'repository':str(root),'seconds':time.monotonic()-started,'commands':commands,'results':results,'wrapper_sha256':sha(Path(__file__)),'scope_limitation':'Reproduces selected fixed numerical source/math/audit cones. Does not replace the later campaign canonical/current-math delta replay or claim whole IEANTN source verification.'})
    except BaseException as error:
        publish(a.out/'FAILURE.json',{'status':'NO_COMPLETE_ACCEPTANCE','error':str(error),'mode':a.mode,'commands':commands,'completed':results});raise
if __name__=='__main__':main()
