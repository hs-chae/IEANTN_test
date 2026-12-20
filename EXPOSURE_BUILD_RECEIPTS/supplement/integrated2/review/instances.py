import os
def instances():
 total=0
 for d in os.scandir('/proc'):
  try:
   if not d.name.isdigit() or d.stat().st_uid!=os.getuid():continue
   for fd in os.scandir(d.path+'/fd'):
    try:total+=os.readlink(fd.path)=='anon_inode:inotify'
    except OSError:continue
  except OSError:pass
 return total
