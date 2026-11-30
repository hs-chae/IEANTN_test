#!/usr/bin/python3
"""Fresh source-cold application rebuild and numerical reproduction.
Only pinned generic Lean/Mathlib objects are inherited. All application modules,
including the105 packed banks and126 C traces, are rebuilt in this run. A later
--resume may append final roots, reusing only this same run's checked fresh objects.
"""
import argparse,concurrent.futures,hashlib,importlib.util,json,os,re,shutil,signal,subprocess,time
from pathlib import Path

STOP=False

def need(value,message):
    if not value:raise ValueError(message)
def sha(path):
    need(path.is_file() and not path.is_symlink(),'Missing/aliased file '+str(path))
    h=hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda:f.read(2**20),b''):h.update(block)
    return h.hexdigest()
def load(path):
    def pairs(rows):
        out={}
        for k,v in rows:need(k not in out,'Duplicate JSON key '+k);out[k]=v
        return out
    return json.loads(path.read_bytes(),object_pairs_hook=pairs,
      parse_constant=lambda _:(_ for _ in ()).throw(ValueError('Nonfinite JSON')))
def atomic(path,value):
    tmp=path.with_name('.'+path.name+'.pending-'+str(os.getpid()))
    with tmp.open('w')as f:json.dump(value,f,indent=2,allow_nan=False);f.write('\n');f.flush();os.fsync(f.fileno())
    tmp.replace(path)
def generic(name):
    return name in {'Mathlib','Lean','Std','Init','Aesop','Qq','Batteries','Plausible','ProofWidgets'}or name.startswith(('Mathlib.','Lean.','Std.','Init.','Aesop.','Qq.','Batteries.','Plausible.','ProofWidgets.'))
def imports(path):
    out=[]
    for text in path.read_text().splitlines():
        m=re.fullmatch(r'import\s+([A-Za-z0-9_. ]+)',text.strip())
        if m:out.extend(m[1].split())
        elif re.match(r'\s*(?:public\s+)?import\b',text):raise ValueError('Unsupported import syntax')
    return out

def validate(repo,context,manifest):
    need(context['status']=='PINNED_GENERIC_ARGUMENTS_ONLY_NOT_MATHEMATICAL_PROOF','Generic-only context required')
    compiler=Path(context['compiler']).resolve(strict=True);need(sha(compiler)==context['compiler_sha256'],'Lean compiler hash changed')
    paths=context['generic_lean_path'].split(':');need(len(paths)==len(context['generic_dependencies']),'Generic path/dependency count differs')
    for raw,dep in zip(paths,context['generic_dependencies']):
        path=Path(raw);need(path.is_dir() and path.name=='lean','Generic object path malformed')
        root=path.parents[3];actual=subprocess.check_output(['git','-C',str(root),'rev-parse','HEAD'],text=True).strip()
        need(actual==dep['revision'],'Generic dependency revision changed '+dep['name'])
    need(manifest['schema']=='ieantn-full-source-cold-application-v1','Unsupported source map')
    rows={}
    for row in manifest['sources']:
        n=row['module'];need(re.fullmatch(r'[A-Za-z][A-Za-z0-9_.]*',n)is not None,'Invalid compiler module identity')
        need(n not in rows and not generic(n),'Duplicate/generic application identity')
        source=(repo/row['file']).resolve(strict=True);need(source.is_relative_to(repo),'Source escapes canonical repository')
        need(sha(source)==row['sha256'],'Changed canonical source '+n)
        parsed=imports(source);need(parsed==[d['module']for d in row['imports']],'Import map differs '+n)
        text=source.read_text();need(re.search(r'^\s*set_option\s+debug\.skipKernelTC\s+true',text,re.M)is None,'Kernel checking disabled')
        need(re.search(r'^\s*axiom\s',text,re.M)is None,'New application axiom')
        rows[n]={**row,'canonical':source,'dependencies':[d for d in parsed if not generic(d)]}
    for row in rows.values():need(set(row['dependencies'])<=set(rows),'Application import missing '+row['module'])
    for asset in manifest['compile_time_source_assets']:
        source=(repo/asset['file']).resolve(strict=True);dest=Path(asset['snapshot_file'])
        need(source.is_relative_to(repo)and sha(source)==asset['sha256'],'Compile-time C source asset changed')
        need(not dest.is_absolute()and '..'not in dest.parts,'Asset escapes fresh source snapshot')
    seen=set();active=set()
    def visit(n):
        if n in seen:return
        need(n not in active,'Import cycle');active.add(n)
        for d in rows[n]['dependencies']:visit(d)
        active.remove(n);seen.add(n)
    for n in manifest['roots']:need(n in rows,'Final root absent');visit(n)
    need(seen==set(rows),'Manifest includes nonclosure application sources')
    need({f'ButhePackedGrid{i:03}'for i in range(105)}<=seen,'Incomplete105 packed modules')
    need({f'ButheThetaChunk{i:03}'for i in range(126)}<=seen,'Incomplete126 C trace modules')
    return compiler,rows

def command(cmd,work,label):
    stdout=work/(label+'.stdout');stderr=work/(label+'.stderr');started=time.monotonic()
    q=subprocess.run(list(map(str,cmd)),stdout=stdout.open('xb'),stderr=stderr.open('xb'),check=False)
    need(q.returncode==0,'Reproduction command failed '+label)
    return {'command':list(map(str,cmd)),'seconds':time.monotonic()-started,'returncode':q.returncode,
      'stdout_sha256':sha(stdout),'stderr_sha256':sha(stderr)}

def regenerate(repo,work,rows):
    base=repo/'Solutions/ButheRepair.v1';pv=base/'pv';work.mkdir();records=[]
    def run(label,script,*args):
        row=command(['/usr/bin/python3',script,*args],work,label);records.append(row)
    run('grid-data',base/'reproduction/reproduce_grid_data.py','--repository',repo,'--out',work/'grid-data')
    grid=work/'grid-data/blocks.csv';need(sha(grid)==sha(base/'numerical/prime_blocks.csv'),'Grid regeneration differs')
    run('trace',pv/'generate_theta_trace.py','--out',work/'trace')
    run('post',pv/'generate_theta_post.py','--traces',work/'trace','--out',work/'post')
    run('signed',pv/'generate_theta_signed.py','--traces',work/'trace','--out',work/'signed')
    for stem,namespace,source,dest in [('ButheTheta','ButheRepair.ThetaPV',pv/'buthe_theta_cells.c','theta-frontend'),
      ('ButheMoment','ButheRepair.MomentPV',pv/'moments/prime_block_moment.c','moment-frontend'),
      ('ButheLog','ButheRepair.LogPV',pv/'logs/endpoint_log_lower.c','log-frontend')]:
        run(dest,repo/'Solutions/RHFrontier.v1/pv/generate_frontend.py','--source',source,'--stem',stem,'--namespace',namespace,'--out',work/dest)
    run('packed',base/'analytic/generate_packed_grid.py','--grid',grid,'--output',work/'packed','--manifest',work/'packed-manifest.json')
    run('theta-grid',base/'reproduction/generate_theta_grid.py','--grid',grid,'--out',work/'theta-grid')
    run('fan-numerical',base/'reproduction/generate_fan_finite_inputs.py','--repository',repo,'--out',work/'fan')
    regenerated=[]
    for directory in ['trace','post','signed','theta-frontend','moment-frontend','log-frontend','packed','theta-grid','fan']:
        for source in (work/directory).glob('*.lean'):
            need(source.stem in rows,'Regenerated source missing from closed map '+source.stem)
            need(sha(source)==rows[source.stem]['sha256'],'Regenerated Lean source differs '+source.stem)
            regenerated.append({'module':source.stem,'sha256':sha(source)})
    run('physical-moments',pv/'moments/replay_grid.py','--csv',grid,'--out',work/'physical-moments')
    # This tested log reproducer builds its OWN fresh generic-only proof closure;
    # its objects are never added to the main application LEAN_PATH.
    records.append({'log_reproducer_deferred_to_postbuild':True})
    physical=[]
    for name,flags in [('O0',['-O0']),('O2',['-O2']),('O3',['-O3']),('UBSan',['-O2','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
        binary=work/('theta-'+name)
        physical.append(command(['/usr/bin/gcc','-std=c11','-Wall','-Wextra','-Werror',*flags,pv/'buthe_theta_cells.c','-o',binary],work,'theta-'+name+'-compile'))
        physical.append(command(['/usr/bin/time','-v','-o',work/('theta-'+name+'.time'),binary],work,'theta-'+name+'-run'))
        need((work/('theta-'+name+'-run.stdout')).read_bytes()==b'0\n','C theta success output differs')
    result={'status':'PASS_DETERMINISTIC_REGENERATION_AND_PHYSICAL_PROGRAMS_NOT_LEAN_ACCEPTANCE','commands':records,
      'regenerated_Lean_sources':regenerated,'finite_physical_commands':physical,'large_regenerable_prime_lists_created':False}
    atomic(work/'RESULT.json',result);return result

def disk_bytes(root):
    return sum(p.stat().st_size for p in root.rglob('*')if p.is_file()and not p.is_symlink())
def memory_events():
    try:
        group=next(s.split(':',2)[2]for s in Path('/proc/self/cgroup').read_text().splitlines()if s.startswith('0::'))
        root=Path('/sys/fs/cgroup')/group.lstrip('/')
        return {'events':dict((a,int(b))for a,b in (s.split()for s in(root/'memory.events').read_text().splitlines())),
          'peak_bytes':int((root/'memory.peak').read_text())}
    except (OSError,StopIteration,ValueError):return {'unavailable':True}

def main():
    global STOP
    parser=argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--repository',type=Path,required=True);parser.add_argument('--context',type=Path,required=True)
    parser.add_argument('--manifest',type=Path,required=True);parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--jobs',type=int,choices=[1,4],default=4);parser.add_argument('--resume',action='store_true')
    parser.add_argument('--validate-only',action='store_true');args=parser.parse_args()
    repo=args.repository.resolve(strict=True);context=load(args.context);manifest=load(args.manifest)
    compiler,rows=validate(repo,context,manifest);out=args.out.resolve()
    need(out!=repo and not out.is_relative_to(repo),'Reproduction output must be outside publication checkout')
    if args.validate_only:
        need(not out.exists(),'Fresh validation output required');out.mkdir(parents=True)
        atomic(out/'RESULT.json',{'status':'VALIDATED_ONLY_NO_NUMERICAL_OR_PROOF_ACCEPTANCE','modules':len(rows),
          'roots':manifest['roots'],'manifest_sha256':sha(args.manifest),'runner_sha256':sha(Path(__file__))});return
    if args.resume:need((out/'STARTED.json').is_file(),'Resume requires the SAME fresh build root')
    else:need(not out.exists(),'Fresh build output required');out.mkdir(parents=True)
    for name in ['source','objects','logs','receipts','history']: (out/name).mkdir(exist_ok=True)
    if args.resume:
        header=load(out/'STARTED.json');need(header['compiler_sha256']==sha(compiler)and header['context_sha256']==sha(args.context),'Resumed generic environment changed')
    else:
        header={'compiler_sha256':sha(compiler),'context_sha256':sha(args.context),'manifest_sha256':sha(args.manifest),
          'runner_sha256':sha(Path(__file__)),'application_objects_inherited':False,'command':__import__('sys').argv,
          'numerical_sources':[{'file':relative,'sha256':sha(repo/relative)} for relative in [
            'Solutions/ButheRepair.v1/pv/buthe_theta_cells.c',
            'Solutions/ButheRepair.v1/pv/moments/prime_block_moment.c',
            'Solutions/ButheRepair.v1/pv/logs/endpoint_log_lower.c']]}
        atomic(out/'STARTED.json',header)
    atomic(out/'history'/('manifest-'+sha(args.manifest)+'.json'),manifest)
    for asset in manifest['compile_time_source_assets']:
        dest=out/'source'/asset['snapshot_file'];dest.parent.mkdir(parents=True,exist_ok=True)
        if dest.exists():need(sha(dest)==asset['sha256'],'Previously copied compile-time asset changed')
        else:dest.write_bytes((repo/asset['file']).read_bytes())
    completed={}
    for name,row in rows.items():
        dest=out/'source'/(name.replace('.','/')+'.lean');dest.parent.mkdir(parents=True,exist_ok=True)
        if dest.exists():need(sha(dest)==row['sha256'],'Previously snapshotted source changed '+name)
        else:dest.write_bytes(row['canonical'].read_bytes())
        receipt=out/'receipts'/(name+'.json')
        if receipt.exists():
            previous=load(receipt);need(previous['source_sha256']==row['sha256'],'Old fresh receipt source changed')
            need(sha(out/'objects'/(name.replace('.','/')+'.olean'))==previous['object_sha256'],'Same-run fresh object changed')
            need(sha(out/'logs'/(name+'.stdout'))==previous['stdout_sha256']and sha(out/'logs'/(name+'.stderr'))==previous['stderr_sha256'],'Same-run diagnostics changed')
            completed[name]=previous
    if not args.resume:regenerate(repo,out/'regeneration',rows)
    started=time.monotonic();before=memory_events();environment=dict(os.environ)
    environment.pop('LEAN_SRC_PATH',None);environment['LEAN_PATH']=str(out/'objects')+':'+context['generic_lean_path']
    need(environment['LEAN_PATH'].split(':')[1:]==context['generic_lean_path'].split(':'),'Unexpected application fallback')
    def compile_one(name):
        row=rows[name];source=out/'source'/(name.replace('.','/')+'.lean');obj=out/'objects'/(name.replace('.','/')+'.olean');obj.parent.mkdir(parents=True,exist_ok=True)
        need(sha(source)==row['sha256']and sha(row['canonical'])==row['sha256'],'Source changed before compilation '+name)
        prefix=out/'logs'/name;stdout=Path(str(prefix)+'.stdout');stderr=Path(str(prefix)+'.stderr');timing=Path(str(prefix)+'.time')
        cmd=['/usr/bin/time','-v','-o',str(timing),'prlimit','--as=unlimited','--stack=268435456','--',str(compiler),'-j1','--root='+str(out/'source'),'-o',str(obj),str(source)]
        tick=time.monotonic()
        with stdout.open('xb')as so,stderr.open('xb')as se:q=subprocess.run(cmd,stdout=so,stderr=se,cwd=out,env=environment,check=False)
        text=stdout.read_text()+stderr.read_text();rss=re.search(r'Maximum resident set size \(kbytes\):\s*([0-9]+)',timing.read_text())
        record={'module':name,'canonical_source':row['file'],'source_sha256':row['sha256'],'command':cmd,
          'returncode':q.returncode,'seconds':time.monotonic()-tick,'peak_RSS_KiB':int(rss[1])if rss else None,
          'stdout_sha256':sha(stdout),'stderr_sha256':sha(stderr),'time_sha256':sha(timing)}
        if q.returncode!=0 or not obj.exists()or re.search(r'PANIC|error(?:\([^)]*\))?:|sorryAx|declaration uses [\'`]sorry',text):
            atomic(out/'receipts'/(name+'.FAILED.json'),record);raise ValueError('Actual Lean build failure '+name)
        for values in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',text,re.S):need({v.strip()for v in values.split(',')if v.strip()}<={'propext','Classical.choice','Quot.sound'},'Nonstandard axiom '+name)
        need(sha(source)==row['sha256']and sha(row['canonical'])==row['sha256'],'Source changed during compilation '+name)
        record['object_sha256']=sha(obj);atomic(out/'receipts'/(name+'.json'),record);return record
    def stop(_signum,_frame):
        global STOP;STOP=True
    signal.signal(signal.SIGTERM,stop);signal.signal(signal.SIGINT,stop)
    pending=set(rows)-set(completed);active={};peak_disk=disk_bytes(out)
    # Prerequisites of large numerical banks are scheduled first, then banks and
    # C traces share the four workers. No worker imports another study's objects.
    numeric_ancestors=set()
    def numeric_dep(n):
        if n in numeric_ancestors:return
        numeric_ancestors.add(n)
        for d in rows[n]['dependencies']:numeric_dep(d)
    for n in rows:
        if n.startswith(('ButhePackedGrid','ButheThetaChunk')):numeric_dep(n)
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs)as pool:
        while pending or active:
            if not STOP:
                ready=sorted((n for n in pending if set(rows[n]['dependencies'])<=set(completed)),key=lambda n:(n not in numeric_ancestors,n))
                for n in ready[:args.jobs-len(active)]:active[pool.submit(compile_one,n)]=n;pending.remove(n)
            if not active:
                need(not pending,'Stopped or cyclic application build');break
            done,_=concurrent.futures.wait(active,timeout=1,return_when=concurrent.futures.FIRST_COMPLETED)
            for future in done:
                name=active.pop(future);completed[name]=future.result();peak_disk=max(peak_disk,disk_bytes(out))
                atomic(out/'PROGRESS.json',{'status':'ACTIVE_SOURCE_COLD_BUILD','completed':len(completed),'total':len(rows),
                  'active':list(active.values()),'last_completed':name,'seconds_this_invocation':time.monotonic()-started,
                  'disk_peak_sampled_bytes':peak_disk,'application_objects_inherited':False})
                print('COMPILED',len(completed),'/',len(rows),name,flush=True)
    need(not STOP and set(completed)==set(rows),'Incomplete actual application build')
    if not args.resume:
        command(['/usr/bin/python3',repo/'Solutions/ButheRepair.v1/pv/logs/reproduce_logs.py','--repository',repo,
          '--context',args.context,'--workspace',out/'physical-logs'],out,'physical-log-reproduction')
    for asset in manifest['compile_time_source_assets']:need(sha(repo/asset['file'])==asset['sha256']and sha(out/'source'/asset['snapshot_file'])==asset['sha256'],'Compile-time C asset changed during full build')
    for item in header['numerical_sources']:need(sha(repo/item['file'])==item['sha256'],'Numerical C source changed during full build')
    after=memory_events();old_result=out/'RESULT.json'
    if old_result.exists():shutil.copyfile(old_result,out/'history'/('result-'+sha(old_result)+'.json'))
    atomic(old_result,{'status':'PASS_FRESH_SOURCE_COLD_APPLICATION_ROOTS_AND_NUMERICAL_REPRODUCTION',
      'roots':manifest['roots'],'rows':[completed[n]for n in rows],'module_count':len(rows),'packed_numerical_modules':105,
      'C_source_trace_modules':126,'seconds_this_invocation':time.monotonic()-started,'compiler_sha256':sha(compiler),
      'context_sha256':sha(args.context),'manifest_sha256':sha(args.manifest),'runner_sha256':sha(Path(__file__)),
      'LEAN_PATH':environment['LEAN_PATH'],'application_objects_inherited':False,'same_run_fresh_objects_reused_on_append':args.resume,
      'memory_before':before,'memory_after':after,'disk_final_bytes':disk_bytes(out),'disk_peak_sampled_bytes':max(peak_disk,disk_bytes(out)),
      'final_Solution_and_closure_audit_must_be_present_in_roots_before_whole_project_completion':True})
    print('PASS_SOURCE_COLD_APPLICATION',len(rows),'modules',flush=True)
if __name__=='__main__':main()
