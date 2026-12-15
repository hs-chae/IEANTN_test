"""Read a completed adaptive reproduction and constrain its evidence projection."""
from pathlib import Path
import json,hashlib,gzip,sys
def require(ok,msg):
 if not ok:raise ValueError(msg)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_bytes())
def project(root):
 a,b,c=[root/i for i in ['RECEIPT.json','final-audit/RECEIPT.json','namespace/work/results/RECEIPT.json']]
 outer,final,body=map(read,(a,b,c))
 require(outer['status']=='COMPLETE_ADAPTIVE_REPRODUCTION_PASS' and outer['final_stage_receipt_sha256']==sha(b),'wrapper')
 require(final['status']=='FINAL_STRICT_ACCEPTANCE_PASS' and final['producer_receipt_sha256']==sha(c),'audit')
 require(outer['source_lock_sha256']==final['source_lock_sha256']==body['source_lock_sha256'],'source')
 require(body['status']=='PASS_FOUR_SOURCE_FIRST_PROGRAMS_AND_UNCHANGED_LCM_CONSUMERS','producer')
 require(body['application_object_inputs'] is False and final['application_object_inputs'] is False,'reused object')
 require(len(body['records'])==body['source_modules']==final['source_modules']==1792,'modules')
 require(len({r['module'] for r in body['records']})==1792 and all(x['exit_code']==0 for x in body['records']),'modules')
 require(len(body['audited_declarations'])==final['closed_final_declarations']==16 and set(body['audited_declarations'])==set(body['final_axioms']),'roots')
 require(set(final['allowed_axioms'])=={'Classical.choice','propext','Quot.sound'} and all(set(v)<=set(final['allowed_axioms'])for v in body['final_axioms'].values()),'axioms')
 require(len(body['actual_C'])==final['source_first_programs']==4 and len({r['source_sha256'] for r in body['actual_C']})==4,'units')
 for r in body['actual_C']:
  require(r['runs'] and all(x['exit_code']==0 for x in r['runs']),r['label'])
  for x in r['runs']:x.pop('command')
 for r in body['records']:r.pop('command')
 return dict(outer={k:v for k,v in outer.items() if k!='records'},outer_hash=sha(a),audit=final,execution=body)
if __name__=='__main__':
 data=json.dumps(project(Path(sys.argv[1])),sort_keys=True,separators=(',',':')).encode()
 with open(sys.argv[2],'xb')as out:out.write(gzip.compress(data,mtime=0))
 print(hashlib.sha256(data).hexdigest())
