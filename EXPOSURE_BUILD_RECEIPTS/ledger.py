"""Hash immutable Git blobs directly, including link text, with content-origin labels."""
from pathlib import Path
import os,subprocess as sp,json,hashlib,gzip,collections,sys,concurrent.futures
science='a35c1ee8cc6c648379b3c0cbe5c854f438dc5795'
base='a146837aaab2904383ddf6982f88c696f91ce9e8'
merged='6cdf653998e6a12e4d47228605e4b90d4cffabeb'
synergy='30f672d9c6cb3c6ee5e169a63ebe2b84ea7ce16a'
vector='1710b5f9a2b613e9527884d27644b2b70ad3266e'
def need(ok,msg):
 if not ok:raise ValueError(msg)
def sha(b):return hashlib.sha256(b).hexdigest()
def git(n,*args):return sp.check_output(['git','-C',n,*args])
def tree(n,pin):
 t={}
 for row in git(n,'ls-tree','-rz',pin).split(b'\0')[:-1]:
  head,path=row.split(b'\t',1);mode,kind,oid=head.decode().split()
  need(kind=='blob' and path.decode() not in t,'unexpected tree')
  t[path.decode()]=(mode,oid)
 return t
def reader(n,rows):
 proc=sp.Popen(['git','-C',n,'cat-file','--batch'],stdin=sp.PIPE,stdout=sp.PIPE)
 def write():
  proc.stdin.write(''.join(a+'\n' for a in rows).encode());proc.stdin.close()
 with concurrent.futures.ThreadPoolExecutor(max_workers=1) as ex:
  future=ex.submit(write)
  for a in rows:
   x,kind,size=proc.stdout.readline().decode().split()
   need(x==a and kind=='blob','batch sequence')
   b=proc.stdout.read(int(size));need(len(b)==int(size) and proc.stdout.read(1)==b'\n','truncated')
   yield a,b
  future.result()
 need(proc.wait()==0,'batch failure')
def build(n,ports):
 old=tree(n,base);m=tree(n,merged);s=tree(n,synergy);t=tree(n,science)
 table={r['destination']:r for r in json.loads(ports.read_text())}
 need(len(table)==295,'ports')
 rows={};seen=set()
 for oid,b in reader(n,sorted({i[1] for i in t.values()})):
  rows[oid]=(len(b),sha(b))
 for k,(mode,oid) in sorted(t.items()):
  size,h=rows[oid]
  if k in table:
   p=table[k];need(p['result_sha256']==h,k)
   donor=git(n,'show',p['commit']+':'+p['source']);need(sha(donor)==p['source_sha256'],k)
   for x,y in p['replacements']:donor=donor.replace(x.encode(),y.encode())
   need(sha(donor)==h,k);source=p['commit'];role='ported';seen.add(k)
  elif old.get(k)==t[k]:source=base;role='base'
  elif m.get(k)==t[k]:source=synergy if t[k]==s.get(k) else merged;role='merge'
  elif k.endswith(('/Challenge.lean','/fingerprints.json')) or k=='IEANTN/Nodes.lean':source=science;role='generated'
  elif k.startswith(('IEANTN/Nodes/SourceVectorPNT/v1/','Solutions/SourceVectorPNT.v1/')):source=vector;role='uncommitted-overlay'
  else:raise ValueError(k)
  yield [k,mode,oid,size,h,source,role]
 need(seen==set(table),'missing ports')
def main():
 n=Path(sys.argv[1]);out=Path(sys.argv[2])
 tmp=out.with_suffix('.pending')
 stats=collections.Counter();state=hashlib.sha256()
 with tmp.open('xb') as raw,gzip.GzipFile(filename='',mode='wb',fileobj=raw,mtime=0) as stream:
  for row in build(n,Path(sys.argv[3])):
   b=(json.dumps(row,ensure_ascii=True)+'\n').encode();state.update(b);stream.write(b);stats[row[-1]]+=1
 if out.exists():
  need(gzip.decompress(out.read_bytes())==gzip.decompress(tmp.read_bytes()),'ledger drift');tmp.unlink()
 else:os.replace(tmp,out)
 print(json.dumps(dict(rows=sum(stats.values()),group=stats,uncompressed_sha256=state.hexdigest())))
if __name__=='__main__':main()
