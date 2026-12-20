from match import *
D=ROOT/'design';R=ROOT/'private/runs'
def schedule():
 seed='integrated-pv-20261220-v2'
 def key(s):return sha((seed+s).encode())
 order=[]
 for i in (0,):
  wave=[]
  for code in sorted([u+str(j) for u in 'UWR'for j in range(1+i,7+i)],key=key):
   wave.append(sorted([code+'-'+a for a in ['NL','full']],key=key))
  order.append(wave)
 return order
def packet(r):return r[0]+('A' if int(r[1])<=3 else 'B')
def task(key,j):
 r,a=key.split('-')
 def txt(f):return (D/f).read_text().strip()
 return '\n\n'.join(([txt('common.txt'),txt('CHALLENGES/'+packet(r)+'.txt'),txt(a)] if j==1 else [])+[f'Research turn {j} of 8. '+txt('turns').splitlines()[j-1]+' Same allocation this turn, 28 tool calls including at most 8 local index requests, target 5500 generated tokens.'])
def verify():
 m=read(ROOT/'receipts/isolation_preflight.json');require(len(m['checks'])==41 and all(m['checks'].values()) and m['passed'] and m['runner_sha256']==hashfile(ROOT/'tools/isolated_compute.py'),'sandbox')
 v=read(ROOT/'receipts/adversarial.json');require(len(v)==84 and all(v.values()),'adversarial')
 p=hashdir(ROOT/'corpus/common');n=hashdir(ROOT/'compute/network/full')
 require(n=='cb81931872bfe14bb3717f2e669659c379d33ddd3274685cc6e7f2bf8ccd6bcc','export')
 require(hashdir(ROOT/'corpus/common/input')==hashdir(D/'input'),'input')
 for a in ('NL','full'):
  x=read(ROOT/'private'/('check'+a)/'receipt.json')
  require(x['status']=='PASS_SEALED_ROUTING_ONLY'and x['controller_sha256']==hashfile(ROOT/'tools/runtime.py') and all(x['checks'].values()) and x['sandbox_sha256']==m['runner_sha256'] and x['arm']==a and x['papers']==p and x['export']==n and x['broker_sha256']==hashfile(ROOT/'tools/paper_service.py'),'controls')
 files={str(o.relative_to(ROOT)):hashfile(o)for folder in ['design','tools','receipts','control/model']for o in sorted((ROOT/folder).rglob('*'))if o.is_file() and o.name not in ['smoke-leanT.json','smoke-leanCover.json','smoke-scoped.json'] and '__pycache__'not in o.parts}
 require(len(read(ROOT/'receipts/common.json'))==80 and len(v)==84 and all(read(ROOT/'private'/('check'+arm)/'receipt.json')['cli']==sp.check_output(['codex','--version'],text=True).strip()for arm in ['NL','full']),'paper gate')
 m=read(ROOT/'receipts/INPUTS_MANIFEST.json')
 require(m['network']==n and m['common']==p and m['verified'] and m['toolchain']==(ROOT/'receipts/image').read_text().strip(),'snapshot')
 return dict(full=n,papers=p,generic=(ROOT/'receipts/image').read_text().strip(),base='4520282a38469b735a585512d3fbd3c92f4b2bde',files=files,order=schedule(),cli=sp.check_output(['codex','--version'],text=True).strip(),model='gpt-6.3-astra',tasks={k:[sha(task(k,j).encode())for j in range(1,9)]for w in schedule()for b in w for k in b})
def lock():
 pin=(ROOT/'control/pin').read_text().strip();require(len(pin)==40 and pin.isalnum(),'pin')
 raw=sp.check_output(['git','-C',ROOT/'publication','show',pin+':EXPOSURE_BUILD_RECEIPTS/supplement/integrated2/freeze.json'])
 cfg=verify();require(cfg==json.loads(raw)==read(ROOT/'public/freeze.json'),'freeze')
 return cfg
if __name__=='__main__':
 require(not R.exists(),'trials exist')
 cfg=verify();require(len(cfg['tasks'])==36,'population')
 save(ROOT/'public/freeze.json',cfg)
