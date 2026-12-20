from pathlib import Path
import os,json,hashlib,stat,re,collections
from match import *
keys=[b'IEANTN',b'ieantn',b'lcmUpto_not_highlyAbundant_of_primeGap',b'exposure_test',b'RamanujanGap.v7',b'ivy-pushed-',b'proofartsledger',b'DudekPlatt.v',b'E1TwoTracks',b'Astra63',b'hs-chae',b'qrh-2pv',b'primecover454']
keys2=[b'ivy-blue-20261220',b'IEANTN_BLUEPRINT_PHASE1',b'EXPOSURE_BUILD_RECEIPTS',b'Winner_Program_Agent',b'IEANTN_Offline_Integrated',b'j^4/(lambda',b'j^3/(lambda']
out={};probes=[]
for folder in ['compute/generic','/usr/bin','/usr/include','/usr/lib','corpus/common','compute/network/full']:
 full=folder.endswith('full')
 stats=collections.Counter();state=hashlib.sha256()
 for f in sorted(Path(folder).rglob('*')):
  if f.is_dir()and not f.is_symlink():continue
  path=str(f.relative_to(folder))
  if f.is_symlink():data=os.fsencode(os.readlink(f));stats['link']+=1
  elif f.is_file():data=f.read_bytes();stats['file']+=1
  else:raise ValueError(f)
  stats['bytes']+=len(data)
  state.update(path.encode()+b'\x00'+hashlib.sha256(data).digest())
  for key in (keys[3:4]+keys[5:7]+keys[8:10] if full else keys)+keys2:
   if key in data or key in path.encode():probes.append((folder,path,key.decode()))
 out[folder]=[stats,state.hexdigest()]
 print(folder,stats,probes[:12],flush=True)
save(ROOT/'records/scan.json',dict(views=out,hits=probes))
