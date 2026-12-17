"""Measure an actual child from inside the isolated workspace. No shell evaluation."""
import json,sys,resource,time,subprocess as sp
t=time.monotonic()
r=sp.run(sys.argv[1:],capture_output=True)
ru=resource.getrusage(resource.RUSAGE_CHILDREN)
import hashlib
log=r.stdout+r.stderr
sys.stdout.buffer.write(log)
print(json.dumps(dict(rc=r.returncode,seconds=round(time.monotonic()-t,4),cpu=round(ru.ru_utime+ru.ru_stime,4),rssKiB=ru.ru_maxrss,log=hashlib.sha256(log).hexdigest())),file=sys.stderr)
