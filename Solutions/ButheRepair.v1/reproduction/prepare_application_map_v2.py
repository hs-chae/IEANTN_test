#!/usr/bin/python3
"""Create a source-only canonical import census for a fresh application build.
Accepted historical receipts associate sources only; no object is exported/reused.
New explicitly named sources remain pending until the fresh Lean build accepts them.
"""
import argparse,hashlib,json,os,re
from pathlib import Path

def need(value,message):
    if not value: raise ValueError(message)
def sha(path):
    need(path.is_file() and not path.is_symlink(),'Missing/aliased source '+str(path))
    return hashlib.sha256(path.read_bytes()).hexdigest()
def load(path):
    def pairs(rows):
        out={}
        for k,v in rows:
            need(k not in out,'Duplicate JSON key '+k);out[k]=v
        return out
    return json.loads(path.read_bytes(),object_pairs_hook=pairs,
      parse_constant=lambda _:(_ for _ in ()).throw(ValueError('Nonfinite JSON')))
def generic(module):
    return module in {'Mathlib','Lean','Std','Init','Aesop','Qq','Batteries','Plausible','ProofWidgets'} or module.startswith(('Mathlib.','Lean.','Std.','Init.','Aesop.','Qq.','Batteries.','Plausible.','ProofWidgets.'))
def imports(path):
    out=[]
    for line,text in enumerate(path.read_text().splitlines(),1):
        m=re.fullmatch(r'import\s+([A-Za-z0-9_. ]+)',text.strip())
        if m:
            out.extend({'module':n,'line':line,'generic':generic(n)} for n in m[1].split())
        elif re.match(r'\s*(?:public\s+)?import\b',text):
            raise ValueError('Unsupported import syntax in '+str(path)+':'+str(line))
    return out

def main():
    p=argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument('--repository',type=Path,required=True);p.add_argument('--index',type=Path,required=True)
    p.add_argument('--receipt',type=Path,action='append',default=[])
    p.add_argument('--source',action='append',default=[],help='MODULE=repository/relative/file.lean')
    p.add_argument('--root',action='append',required=True);p.add_argument('--out',type=Path,required=True)
    p.add_argument('--runtime-type-root',action='append',default=[])
    p.add_argument('--runtime-import',action='append',default=[],help='AUDIT_MODULE=TYPE_FIXTURE_MODULE')
    a=p.parse_args();repo=a.repository.resolve(strict=True);sources={};origins=[]
    def add(module,path,digest,origin):
        path=path.resolve(strict=True);need(sha(path)==digest,'Changed associated source '+module)
        if module in sources:
            need(sources[module]['sha256']==digest,'Conflicting current source '+module)
            if not path.is_relative_to(repo):return
        sources[module]={'module':module,'path':path,'sha256':digest,'origin':origin}
    index=load(a.index);need(index['status']=='SOURCE_ASSOCIATED_CURRENT_STUDY_NAMESPACE_INDEX_NOT_NEW_COMPILATION','Wrong namespace index')
    for row in index['rows']:add(row['module'],Path(row['source']),row['source_sha256'],'source-associated-index')
    origins.append({'kind':'source-index','sha256':sha(a.index)})
    for rel,key in [('Solutions/ButheRepair.v1/pv/reproduction/EXTENSION_SOURCE_IMPORT_MAP.json','source_map'),('Solutions/ButheRepair.v1/reproduction/CONSUMER_MODULES.json','modules')]:
        path=repo/rel;data=load(path)
        for row in data[key]:add(row['module'],repo/row.get('file',row.get('relative_source','')),row['sha256'],rel)
        origins.append({'kind':rel,'sha256':sha(path)})
    for path in a.receipt:
        data=load(path);need(data['status'].startswith('PASS_') or data['status']=='DERIVED_INDEX_NOT_NEW_COMPILATION','Unrecognized source-association receipt')
        for row in data['rows']:add(row['module'],Path(row['source']),row.get('source_sha256',row.get('sha256')),'additional accepted source receipt')
        origins.append({'kind':'accepted-source-receipt','sha256':sha(path)})
    for text in a.source:
        need(text.count('=')==1,'Explicit source must be MODULE=relative/file')
        module,relative=text.split('=');path=repo/relative;need(path.resolve().is_relative_to(repo),'New source outside repository')
        add(module,path,sha(path),'explicit-new-source-requires-fresh-Lean-compilation')
    runtime={};fixtures=set(a.runtime_type_root)
    need(not fixtures.intersection(a.root),'Type fixtures must not be mathematical proof roots')
    for value in a.runtime_import:
        need(value.count('=')==1,'Runtime audit dependency must be AUDIT=FIXTURE')
        owner,fixture=value.split('=');need(fixture in fixtures,'Runtime import is not an isolated type fixture')
        runtime.setdefault(owner,[]).append(fixture)
    seen=set();active=set();order=[]
    def visit(name):
        if generic(name) or name in seen:return
        need(name in sources,'Unmapped application import '+name)
        need(name not in active,'Import cycle '+name);active.add(name)
        row=sources[name];need(row['path'].is_relative_to(repo),'Noncanonical/private source '+name)
        row['imports']=imports(row['path'])
        for dep in row['imports']:
            need(name in fixtures or dep['module']not in fixtures,'Mathematical source imports admitted type fixture')
            visit(dep['module'])
        for dep in runtime.get(name,[]):visit(dep)
        active.remove(name);seen.add(name);order.append(name)
    for root in a.root:need(not generic(root),'Application root required');visit(root)
    for root in fixtures:visit(root)
    need(set(runtime)<=seen,'Runtime audit owner is outside selected closure')
    need({f'ButhePackedGrid{i:03}'for i in range(105)}<=seen,'Incomplete105 packed numerical modules')
    need({f'ButheThetaChunk{i:03}'for i in range(126)}<=seen,'Incomplete126 C source trace modules')
    rows=[{'module':n,'file':str(sources[n]['path'].relative_to(repo)),'sha256':sources[n]['sha256'],
      'imports':sources[n]['imports'],'source_association':sources[n]['origin'],
      'role':'statement-type-fixture'if n in fixtures else'proof-application','runtime_prerequisites':runtime.get(n,[])}for n in order]
    assets={}
    for name in order:
        for relative in re.findall(r'include_str\s+"([^"]+)"',sources[name]['path'].read_text()):
            original=(sources[name]['path'].parent/relative).resolve(strict=True)
            need(original.is_relative_to(repo),'Compile-time source asset escapes repository')
            snapshot=Path(os.path.normpath(str(Path(name.replace('.','/')+'.lean').parent/relative)))
            need(not snapshot.is_absolute()and '..'not in snapshot.parts,'Compile-time asset escapes snapshot')
            key=str(snapshot);entry={'file':str(original.relative_to(repo)),'snapshot_file':key,'sha256':sha(original)}
            if key in assets:need(assets[key]==entry,'Compile-time source asset collision')
            assets[key]=entry
    need(not a.out.exists(),'Fresh map required');a.out.parent.mkdir(parents=True,exist_ok=True)
    data={'schema':'ieantn-full-source-cold-application-v1','status':'CANONICAL_SOURCE_MANIFEST_REQUIRES_FRESH_LEAN_ACCEPTANCE',
      'roots':a.root,'runtime_type_roots':sorted(fixtures),'runtime_imports':runtime,'module_count':len(rows),'packed_numerical_modules':105,'C_trace_modules':126,
      'sources':rows,'compile_time_source_assets':list(assets.values()),'source_association_inputs':origins,'old_application_objects_reused':False,
      'generator_sha256':sha(Path(__file__))}
    tmp=a.out.with_name('.'+a.out.name+'.pending-'+str(os.getpid()));tmp.write_text(json.dumps(data,indent=2,allow_nan=False)+'\n');os.link(tmp,a.out);tmp.unlink()
    print('SOURCE_MAP_READY',len(rows),'modules')
if __name__=='__main__':main()
