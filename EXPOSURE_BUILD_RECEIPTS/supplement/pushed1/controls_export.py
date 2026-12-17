from extract import *
def output():
 q={}
 for f in ['probe','checkNL','checkfull']:
  p=ROOT/'private'/f/'receipt.json'
  s=read(p)
  q[f]={k:v for k,v in s.items()if k in 'start end cli kind model_requested checks broker_sha256 sandbox_sha256 arm status export papers controller_sha256 gate_sha256 hook_sha256 enabled_calls controller_observed_model'.split()}
  q[f]['original_hash']=hashfile(p)
  require(all(s['checks'].values()),'controls')
  for n in ['fixture.json','probe-outputs.json']:
   t=p.with_name(n)
   if t.exists():q[f][n]=hashfile(t)
 save(P/'controls.json',q)
if __name__=='__main__':output()
