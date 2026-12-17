"""An independent nonblocking inotify access log on private per-trial copies."""
import os,struct,ctypes
from pathlib import Path
class Watch:
 def __init__(self,roots):
  lib=ctypes.CDLL(None,use_errno=True)
  self.fd=lib.inotify_init1(os.O_CLOEXEC|os.O_NONBLOCK)
  for i in range(25):
   if self.fd>=0:break
   import time
   time.sleep(1)
   self.fd=lib.inotify_init1(os.O_CLOEXEC|os.O_NONBLOCK)
  if self.fd<0:raise OSError(ctypes.get_errno(),'init')
  self.names={}
  for root,name in roots:
   for p,dirs,files in os.walk(root):
    key=lib.inotify_add_watch(self.fd,os.fsencode(p),1)
    if key<0:raise OSError(ctypes.get_errno(),'watch')
    self.names[key]=name+'/'+str(Path(p).relative_to(root)).replace('\\','/')
 def drain(self):
  files=set();lost=False
  while True:
   try:b=os.read(self.fd,2**20)
   except BlockingIOError:break
   i=0
   while i<len(b):
    k,mask,c,n=struct.unpack_from('iIII',b,i);i+=16
    f=b[i:i+n].split(b'\0')[0].decode(errors='replace');i+=n
    if mask&16384:lost=True
    if k in self.names and f and not mask&0x40000000:
     files.add(os.path.normpath(self.names[k]+'/'+f))
  return dict(accesses=sorted(files),overflow=lost)
 def close(self):os.close(self.fd)
