"""Search on plain-text documents of the common mount only. No external retrieval."""
from pathlib import Path
import os,sys,numpy as np,onnxruntime as ort,re,json
from tokenizers import Tokenizer
model=Path('control/model')
t=Tokenizer.from_file(str(model/'tokenizer.json'));t.enable_padding();t.enable_truncation(192)
v=ort.SessionOptions();v.intra_op_num_threads=2;v.inter_op_num_threads=1
m=ort.InferenceSession(str(model/'model_quantized.onnx'),v,providers=['CPUExecutionProvider'])
def vec(lines):
 enc=t.encode_batch(lines)
 z={k:np.asarray([getattr(a,f)for a in enc],dtype='int64')for k,f in zip(['input_ids','token_type_ids','attention_mask'],['ids','type_ids','attention_mask'])}
 words=m.run(None,z)[0];x=(words*z['attention_mask'][:,:,None]).sum(axis=1)
 return (x/np.maximum(np.linalg.norm(x,axis=1,keepdims=True),1e-20)).astype('<f4')
def docs(d):
 for p in sorted([*d.glob('*.txt'),*(d/'blueprint').glob('*.txt')]):
  lines=p.read_text().splitlines()
  i=0
  while i<len(lines):
   j=i;chars=0
   while j<len(lines) and chars<480:chars+=len(lines[j])+1;j+=1
   text=' '.join(' '.join(lines[i:j]).split())
   if text:yield [str(p.relative_to(d)),i+1,text]
   i=j
def search(d,q):
 path=d/'index'
 a=json.loads((path/'passages.json').read_bytes());x=np.load(path/'vectors.npy',allow_pickle=False)
 if len(x)!=len(a):raise ValueError('dimension')
 subset=''
 if q.lower().startswith(('blueprint:','papers:')):subset,q=q.split(':',1)
 lit=q.strip().lower().startswith('keyword:')
 q=re.sub(r'(?i)^\s*(?:keyword|theorem|search|semantic|paper|related|references):\s*','',q).strip()
 terms=set(re.findall(r'\w{3,}',q.lower()))
 v=vec([q])[0]
 scores=x@v
 hits=[]
 for i,(n,j,s) in enumerate(a):
  if subset and (subset.lower()=='blueprint')!=n.startswith('blueprint/'):continue
  c=s.lower(); k=int(q.lower()in c)+sum(w in c for w in terms)/max(len(terms),1)
  hits.append((round((0 if lit else float(scores[i]))+k*(1 if lit else .26),5),n,j,s[:600]))
 return sorted(hits,reverse=True)[:10]
if __name__=='__main__':
 if sys.argv[1]=='index':
  d=Path('corpus/common');o=d/'index';o.mkdir(exist_ok=True)
  a=list(docs(d));(o/'passages.json').write_text(json.dumps(a,ensure_ascii=False)+'\n')
  print(len(a),flush=True)
  x=np.concatenate([vec([e[2]for e in a[j:j+16]])for j in range(0,len(a),16)])
  if x.shape!=(len(a),384) or not np.isfinite(x).all():raise ValueError
  np.save(o/'vectors.npy',x,allow_pickle=False)
 else:print(json.dumps(search(Path('corpus/common'),sys.stdin.read()),ensure_ascii=False))
