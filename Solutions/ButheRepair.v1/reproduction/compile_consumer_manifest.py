#!/usr/bin/env python3
"""Explicit source-associated modular compiler; no mathematics is accepted by this script alone."""
from pathlib import Path
import hashlib,json,os,re,subprocess,time,sys
P=Path(sys.argv[1]);plan=json.loads(P.read_text());OUT=Path(plan['out']);CTX=Path(plan['context'])
def need(ok,m):
 if not ok:raise ValueError(m)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
need(not OUT.exists(),'Fresh output directory required');OUT.mkdir();src=OUT/'source';obj=OUT/'objects';src.mkdir();obj.mkdir();ctx=json.loads(CTX.read_text());need(sha(Path(ctx['compiler']))==ctx['compiler_sha256'],'Pinned compiler changed');prefixroots=[];prefixrecords=[]
for pref in plan.get('prefixes',[]):
 p=Path(pref['receipt']);need(sha(p)==pref['sha256'],'Pinned prefix receipt changed');j=json.loads(p.read_text());root=Path(pref['objects']);prefixroots.append(root)
 for row in j['rows']:
  m=row['module'];s=Path(row['source']);o=root/(m.replace('.','/')+'.olean');need(sha(s)==row.get('source_sha256',row.get('sha256')),'Prefix source changed '+m);need(sha(o)==row['object_sha256'],'Prefix object changed '+m)
  prefixrecords.append({'module':m,'source_sha256':sha(s),'object_sha256':sha(o)})
env=dict(os.environ,LEAN_PATH=':'.join(map(str,[obj,*prefixroots]))+':'+ctx['generic_lean_path']);results=[]
for row in plan['modules']:
 m=row['module'];p=Path(row['source']);need(sha(p)==row['sha256'],'Source changed');s=src/(m.replace('.','/')+'.lean');s.parent.mkdir(parents=True,exist_ok=True);s.write_bytes(p.read_bytes());o=obj/(m.replace('.','/')+'.olean');o.parent.mkdir(parents=True,exist_ok=True);tag=m.replace('.','_');cmd=['prlimit','--as=unlimited','--stack=268435456','--',ctx['compiler'],'-j2','--root='+str(src),'-o',str(o),str(s)];start=time.monotonic()
 with (OUT/(tag+'.stdout')).open('xb') as stdout,(OUT/(tag+'.stderr')).open('xb') as stderr:q=subprocess.run(['/usr/bin/time','-v','-o',str(OUT/(tag+'.time')),*cmd],cwd=src,env=env,stdout=stdout,stderr=stderr)
 text=(OUT/(tag+'.stdout')).read_text()+(OUT/(tag+'.stderr')).read_text();result={**row,'source_sha256':row['sha256'],'command':cmd,'returncode':q.returncode,'seconds':time.monotonic()-start,'object_sha256':sha(o) if o.exists() else None,'stdout_sha256':sha(OUT/(tag+'.stdout')),'stderr_sha256':sha(OUT/(tag+'.stderr'))};rss=re.search(r'Maximum resident set size \(kbytes\):\s*(\d+)',(OUT/(tag+'.time')).read_text());result['peak_RSS_KiB']=int(rss[1]) if rss else None;(OUT/(tag+'.COMPILED.json')).write_text(json.dumps(result,indent=2)+'\n')
 need(q.returncode==0 and o.exists(),'Compilation failed '+m);need(not re.search(r'PANIC|error(?:\([^)]*\))?:|sorryAx',text),'Compiler diagnostic rejected '+m);need(sha(p)==row['sha256'],'Source changed while compiling')
 for g in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',text,re.S):need(set(x.strip() for x in g.split(',') if x.strip()) <= {'propext','Classical.choice','Quot.sound'},'Nonstandard axiom '+m)
 results.append(result);print('FRESH_SOURCE_RC0',m,flush=True)
result={'status':'PASS_SELECTED_EXPLICIT_SOURCE_COMPILATION_STD3_AUDIT_NO_FULL_PV_ACCEPTANCE','rows':results,'validated_current_study_prefix':prefixrecords,'prefixes':plan.get('prefixes',[]),'context_sha256':sha(CTX),'compiler_sha256':ctx['compiler_sha256'],'driver_sha256':sha(Path(__file__)),'plan_sha256':sha(P),'source_first_PV_complete':False};(OUT/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n');print(result['status'],flush=True)
