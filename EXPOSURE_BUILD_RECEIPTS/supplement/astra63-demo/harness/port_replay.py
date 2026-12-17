from collect import *
import shlex,concurrent.futures
dest=ROOT/'receipts/port';dest.mkdir(exist_ok=True)
def verify(k):
 q=ROOT/'private/ports'/k;seal=read(q/'seal.json');view=read(q/'entry.json')['arm']
 d=dest/k;d.mkdir()
 files=seal['files'];w='type'+secrets.token_hex(12);p=ROOT/'compute/work'/w;p.mkdir()
 for name,h in files.items():
  if not name.endswith('.lean'):continue
  f=p/name
  require(f.resolve().is_relative_to(p)and hashfile(q/'objects'/h)==h,'identity')
  f.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(q/'objects'/h,f)
 os.chmod(p,0o700)
 if not (p/'Answer.lean').exists():
  save(d/'report.json',dict(key=k,reason='No Answer.lean',checked=False));return
 shutil.copyfile(ROOT/'compute/network/full/tools/prove.py',p/'offline_build.py')
 sp.run([sys.executable,'-IB',pub/'port/audit.py',p/'Audit.lean'],check=True)
 # Test participant files alone. Add approved library locations only for network arms.
 roots='--root /work'
 if view not in ('NL','prose'):
  roots+=' --root /network'
  if view!='noL':
   src=' '.join((q/'objects'/h).read_text(errors='replace')for n,h in files.items()if n.endswith(('.lean','.md')))
   variant='v1' if 'Lcm.v1' in src and 'Lcm.v2' not in src else 'v2'
   if 'LcmDev.lean' not in files:roots+=' --root /network/Solutions/Lcm.'+variant
 cmd='python3 -IB offline_build.py '+roots+' --out /work/build Answer Audit'
 t=time.monotonic()
 r=sp.run([ROOT/'offline.sh',w,view,cmd],capture_output=True)
 v=(r.stdout+r.stderr).decode(errors='replace');(d/'compile.log').write_text(v)
 out=(p/'build/Audit.txt').read_text()if (p/'build/Audit.txt').exists()else ''
 (d/'audit.log').write_text(out)
 ok=False;libs=[];obj={}
 if r.returncode==0:
  build=read(p/'build/compiled.json')
  require(build['roots']==['Answer','Audit']and build['modules']['Answer']['source']==files['Answer.lean'],'answer')
  obj=build['modules'];libs=sorted(set(re.findall(r'^LIBRARY (\S+)',out,re.M)))
  ok=bool(re.search(r'^VISITED [0-9]+$',out,re.M)) and all(out.splitlines().count("'"+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]")==1 for name in ['deliver','consumed'])
  if not ok:print('CHECK AXIOMS',k,out[:300])
 save(d/'report.json',dict(key=k,checked=ok,rc=r.returncode,cmd=cmd,build=obj,seconds=round(time.monotonic()-t,3),library=libs,log=hashfile(d/'compile.log'),audit=hashfile(d/'audit.log'),dir=w,source=files['Answer.lean']))
 print(utc(),k,r.returncode,ok,len(libs),flush=True)
def main():
 work={}
 with concurrent.futures.ThreadPoolExecutor(3)as ex:
  while True:
   for f in sorted((ROOT/'private/ports').glob('*/seal.json')):
    k=f.parent.name
    if k in work or (dest/k).exists():continue
    work[k]=ex.submit(verify,k)
   for v in work.values():
    if v.done():v.result()
   if (ROOT/'records/port-done.json').exists()and all(i.done() for i in work.values()):break
   time.sleep(15)
if __name__=='__main__':main()
