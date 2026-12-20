"""Additional, manuscript-specific execution checks. Only use inside the staged offline harness.
The workstation must have the pinned accelerator and drivers. No evaluation by host shell.
"""
import sys,os,subprocess as sp,time,secrets
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analyze import *
plans={
 'ba55f2':['+band','./band 30 40','./band 41 41','./band 42 42'],
 'b3976f':['+grp','./grp 4 20 1','./grp 19 530 4','./grp 529 1100 8','!g++ -O3 -fopenmp cert.cpp -o cert && OMP_NUM_THREADS=4 ./cert'],

 '102965':['+grid export','./grid 31 42','./grid 42 43','./export 33 41','!g++ -O3 rr.cpp -o rr && ./rr'],
 '33a0e1':['+a','./a 2048 50000 1024 A1','./a 50000 500000 8192 A2','./a 500000 3000000 65536 A3','./a 3000000 6000000 65536 A4','!sha256sum A{1..4} && python3 verify.py'],

 '30d579':['+grid fast','./grid 240 0 25600','./grid 3840 25600 225600','./fast 3840 225600 460800',*[f'./fast 30720 {a} {b}'for a,b in zip([460800,960800,1360800,1660800,1960800],[960800,1360800,1660800,1960800,2300000])],'!g++ -std=c++17 -O3 -ffp-contract=off verify.cpp -o verify && ./verify 460800 960800 1360800 1660800 1960800'],
 '7976ff':['+s big more','for i in 0 1 2 3;do ./s $i;done','!g++ -mcmodel=medium -O3 r.cpp -o r && ./r','for i in {4..11};do ./big $i;done','!g++ -O3 A.cpp -o A && ./A','for i in {12..22};do ./more $i;done','!g++ -mcmodel=medium -O3 ray.cpp -o ray && ./ray 23','!g++ -mcmodel=medium -O3 last.cpp -o last && ./last >lastres && tail lastres'],
 '7e4f2b':['+ray','for j in {29..41};do ./ray $j $((j<31?5:j-26));done','./ray 42 16','./ray 43 17'],
 'd46f51':['+sieve','!python3 proofgpu.py','for j in {32..42}; do ./sieve $j <k$j >v$j;done','!python3 proofgpu.py verify'],

 '92f32b':['+scan end','./scan 29 39','./scan 40 42','./end 43 43','./end 44 44','!sha256sum A[0-9]* && g++ -O3 final.cpp -o run && ./run > final.log && tail -10 final.log'],
 '0a6945':['+window','python3 params.py >params && ./window 32 42 <params'],
 '2ea75c':['+sieve','for k in {29..40}; do ./sieve $((1<<(k-21))) $((2<<(k-21))) $((k-23)); done','./sieve 1048576 1638400 18','./sieve 1638400 2400000 18'],
 '96d4f0':['+gpu','./gpu 10000000000 4500000000000'],
 'fff944':['+cover fast','python3 bins.py 29 40 | ./cover 29 40',*[f'python3 bins.py {i} {i} | ./fast {i} {i}'for i in (41,42,43)]],
 '0c44fc':['+gpu end','./gpu 30 41','./gpu 42 42','./end 43 43'],
 '53cffd':['+bins',*[f'./bins {s} > b{i} && sha256sum b{i}'for i,s in [(4,'1024 8193 64'),(5,'8192 65538 512'),(6,'65536 524290 4096'),(7,'524288 1048579 32768'),(2,'1048576 4718593 65536'),(3,'4718592 9000020 262144'),(8,'4718500 4718600 65536')]],'!g++ -O3 verify.cpp -o verify && ./verify'],
 'b2f1f0':['+run grid','./run 32 4600000000000','./grid 33 43','./grid 43 44','!sha256sum band* && g++ -O3 cert.cpp -o cert && ./cert'],
 'c9ef50':['+sieve','for j in {31..41}; do ./sieve $j 0 16; done','./sieve 42 0 16','./sieve 43 0 4'],
 'ca6bbc':['+pop small','./pop 80000 1800000 >p1 && sha256sum p1','./pop 1800000 3900000 >p2 && sha256sum p2','./small 600 80010 >ps && sha256sum ps','!python3 bins.py'],
 'df80e1':['+A','./A 28 39','./A 40 42'],
 'f09a7c':['+ray ray2','./ray 28 39','./ray 40 40',*[f'./ray2 41 41 {j}'for j in range(4)],'./ray2 42 42 0'],
}
def alternate(root,lane):
 # Post-submission verification only. Identical confinement and source text.
 # Only the visible device, its serialization lock, availability gate and timeout change.
 need(lane in [0,1],'lane')
 bus,minor=[('01','2'),('21','3')][lane]
 launch=root/'tools'/('verify_gpu_'+bus+'.py')
 cfg=load(base/'freeze.json')
 f=root/'tools/isolated_compute.py'
 need(digest(f.read_bytes())==cfg['files']['tools/isolated_compute.py'],'sandbox')
 mapping=Path('/proc/driver/nvidia/gpus/0000:'+bus+':00.0/information').read_text()
 need(re.search(r'Device Minor:\s+'+minor+r'\b',mapping),'device mapping')
 s=f.read_text()
 for a,b in [('00000000:81:00.0','00000000:'+bus+':00.0'),('("6","ctl"','("'+minor+'","ctl"'),('gpu.lock','verify_'+bus+'.lock'),('timeout,45','timeout,180'),('free<10240 or load>95','free<24000 or load>30')]:
  need(s.count(a)==1,'substitution');s=s.replace(a,b)
 if not launch.exists():
  with launch.open('x')as g:g.write(s)
 need(launch.read_text()==s,'launcher')
 return launch
def target(root,out,x,src,steps,lane=None):
 w=root/'compute/work'/('math-'+secrets.token_hex(12))
 out.mkdir(parents=True,exist_ok=True);w.mkdir()
 files={}
 for f,b in src.items():
  if not re.fullmatch('[a-zA-Z0-9_.+-]+',f)or not f.endswith(('.cu','.h','.hpp','.cpp','.cc','.py','.c','.dat','.txt','.csv')):continue
  (w/f).write_bytes(b);files[f]=digest(b)
 launch=root/'tools/isolated_compute.py'if lane is None else alternate(root,lane)
 data=dict(tag=x,files=files,records=[],lane=lane,launcher=digest(launch.read_bytes()))
 for i,step in enumerate(steps):
  c=step[1:]if step.startswith('!')else step
  if step.startswith('+'):c=' && '.join('nvcc -arch=sm_90 -O3 '+p+'.cu -o '+p for p in step[1:].split())
  cmd=(''if step.startswith('!')else '#gpu\n')+'set -e -o pipefail\n'+c
  args=['/usr/bin/python3','-I',launch,'--work',w,'--timeout','300','--','/bin/bash','--noprofile','--norc','-c',cmd]
  for rep in range(9):
   now=datetime.datetime.now(datetime.timezone.utc).isoformat();a=time.monotonic()
   b=sp.run(args,cwd=root,capture_output=True,timeout=480)
   row=dict(step=i,command=cmd,begin=now,code=b.returncode,seconds=round(time.monotonic()-a,3))
   for label,p in [('out',b.stdout),('err',b.stderr)]:
    row[label]=dict(size=len(p),sha=digest(p),text=p[:3500].decode(errors='replace'))
   data['records'].append(row)
   (out/(x+'.tmp')).write_text(json.dumps(data,indent=1,sort_keys=True)+'\n')
   print(now,x,i,b.returncode,row['seconds'],flush=True)
   if b'Shared accelerator busy' not in b.stderr:break
   time.sleep(20)
 (out/(x+'.tmp')).rename(out/(x+'.json'))
 return data
def main():
 root,out=map(lambda p:Path(p).resolve(),sys.argv[1:3])
 a=load(study/'sources.json.gz')
 for x in (sys.argv[3:]or plans):
  k,=[s for s in a['dirs']if digest(('blue-anon-v1-'+s).encode())[:6]==x]
  ms={f:a['objects'][h].encode()for f,h in a['dirs'][k][-1].items()}
  recorded=load(study/'targeted'/(x+'.json'))
  result=target(root,out,x,ms,plans[x],recorded.get('lane'))
  need(result['launcher']==recorded['launcher'],'launcher')
  pick=lambda z:[(r['command'],r['code'],r['out']['sha'])for r in z['records'] if not 'Shared accelerator busy' in r['err']['text']]
  need(result['files']==recorded['files'] and pick(result)==pick(recorded),'different execution output '+x)
if __name__=='__main__':main()
