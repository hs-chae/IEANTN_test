#!/usr/bin/env python3
# Copyright (c) 2026 IEANTN contributors. Apache-2.0; see LICENSE.
# Authors: IEANTN RH frontier research team
"""Portable adapter of the pinned existing resource guard; not mathematical PV."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys

BASE_PIN='cb1219a87d4af8897badd026af849c144441a28866cb089ba03190b11d14b04f'

def need(ok,message):
    if not ok:raise ValueError(message)

def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()

def replace_once(text,old,new):
    need(text.count(old)==1,'pinned guard adaptation does not match exactly')
    return text.replace(old,new,1)

def cpus(value):
    selected=set()
    for part in value.split(','):
        need(re.fullmatch(r'[0-9]+(?:-[0-9]+)?',part)is not None,'invalid CPU set')
        bounds=[int(x)for x in part.split('-')];lo=bounds[0];hi=bounds[-1]
        need(lo<=hi and hi-lo<1024,'invalid CPU range');selected.update(range(lo,hi+1))
    need(selected and selected<=os.sched_getaffinity(0),'requested CPU outside available affinity')
    return ','.join(str(n)for n in sorted(selected))

def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--repository',type=Path,required=True)
    ap.add_argument('--root',type=Path,required=True,help='whole experiment-owned scratch root')
    ap.add_argument('--workspace',type=Path,required=True,help='actual child output/data workspace')
    ap.add_argument('--state',type=Path,required=True,help='fresh supervisor evidence directory')
    ap.add_argument('--name',required=True)
    ap.add_argument('--cpus',required=True,type=cpus)
    ap.add_argument('--memory-gib',type=int,choices=[64,128,300],required=True)
    ap.add_argument('--workspace-gib',type=int,default=192)
    ap.add_argument('--deadline-seconds',type=int,default=21600)
    ap.add_argument('--pin',type=Path,action='append',default=[])
    ap.add_argument('--execute',action='store_true')
    ap.add_argument('command',nargs=argparse.REMAINDER)
    a=ap.parse_args()
    need(hasattr(os,'pidfd_open')and hasattr(signal,'pidfd_send_signal'),
         'Use a Linux Python with pidfd support, for example /usr/bin/python3>=3.10')
    repo=a.repository.resolve(strict=True);root=a.root.resolve(strict=True)
    need(root.is_dir(),'owned scratch root must exist')
    need(1<=a.workspace_gib<=192,'workspace bound must be1..192GiB')
    need(1<=a.deadline_seconds<=86400,'deadline must be1..86400seconds')
    need(re.fullmatch(r'[a-z0-9][a-z0-9-]{0,62}',a.name)is not None,'invalid own unit name')
    workspace=a.workspace.resolve();state=a.state.resolve()
    need(workspace!=root and state!=root and workspace.is_relative_to(root)and state.is_relative_to(root),'workspace/state must be strictly inside owned root')
    need(workspace!=state and not state.is_relative_to(workspace)and not workspace.is_relative_to(state),'separate own workspace and supervisor state')
    need(not os.path.lexists(state),'fresh supervisor state required')
    cmd=a.command[1:]if a.command[:1]==['--']else a.command
    need(cmd and all(isinstance(s,str)and s for s in cmd),'explicit executable argv required')
    original=repo/'Solutions/RH080Next.v1/reproduction/bootstrap_quiescent_resource_guard_v4.py'
    need(sha(original)==BASE_PIN,'frozen resource adapter base changed')
    helper=repo/'Solutions/RH080Next.v1/pv/supervise_resource_run.py'
    text=original.read_text()
    text=replace_once(text,"ORIGINAL=HERE.parent/'pv/supervise_resource_run.py'",'ORIGINAL=Path('+repr(str(helper))+')')
    text=replace_once(text,"need(1<=a.workspace_limit_gib<=24,'Workspace cap must be an integer1..24GiB')","need(1<=a.workspace_limit_gib<=192,'Workspace cap must be an integer1..192GiB')")
    text=replace_once(text,"need(0<a.deadline_seconds<=7200 and .02<=a.sample_seconds<=30,'Bounded deadline/sample interval required')","need(0<a.deadline_seconds<=86400 and .02<=a.sample_seconds<=30,'Bounded deadline/sample interval required')")
    text=replace_once(text,"before.get('memory.max')==str(300*GiB)","before.get('memory.max')==str("+str(a.memory_gib)+"*GiB)")
    old="need(initial+workspace_limit<288*GiB,'Selected bounded workspace plus2GiBFinalreserve does not fit current owned storage')"
    new="owned_initial,_=old.disk_scan(a.workspace)if a.workspace.exists()else(0,[])\n need(initial+max(0,workspace_limit-owned_initial)<288*GiB,'Incremental bounded workspace does not fit current owned storage')"
    text=replace_once(text,old,new)
    minimum_ram=2**40 if a.memory_gib==300 else (a.memory_gib+256)*2**30
    text=replace_once(text,'ram>=2**40 and free>=2**40','ram>='+str(minimum_ram)+' and free>=2**40')
    text=replace_once(text,'Owned physical300GiB/noSwap required','Owned selected'+str(a.memory_gib)+'GiB/noSwap required')
    # The300GiB allowance requires1TiB; smaller caps keep256GiB for the host.
    need("free>=2**40"in text and "row['whole_campaign_bytes']<288*GiB"in text,'resource policy lost')
    pins=[p.resolve(strict=True)for p in a.pin]
    need(len(set(pins))==len(pins)and all(p.is_file()for p in pins),'duplicate or missing source pin')
    state.mkdir(parents=True);guard=state/'resource_guard.py';guard.write_text(text)
    pins=[guard,original,helper,*pins]
    need(len(set(pins))==len(pins),'duplicate internal source pin')
    command=state/'COMMAND.json';command.write_text(json.dumps({'command':cmd,'source_pins':[{'path':str(p),'sha256':sha(p)}for p in pins]},indent=2)+'\n')
    unit='ieantn-repro-'+a.name+'.service';cap=str(a.memory_gib*2**30)
    argv=['systemd-run','--user','--unit='+unit,'--property=MemoryMax='+cap,'--property=MemoryHigh='+cap,'--property=MemorySwapMax=0','--property=OOMPolicy=continue','--property=TasksMax=4096','--property=AllowedCPUs='+a.cpus,'--property=MemoryAccounting=yes','--','/usr/bin/taskset','-c',a.cpus,sys.executable,str(guard),'--root',str(root),'--workspace',str(workspace),'--command',str(command),'--receipt',str(state/'SUPERVISOR.json'),'--live',str(state/'LIVE.json'),'--deadline-seconds',str(a.deadline_seconds),'--workspace-limit-gib',str(a.workspace_gib)]
    receipt={'status':'PREPARED_RESOURCE_HARNESS_NOT_MATHEMATICAL_ACCEPTANCE','unit':unit,'command':argv,'base_source_sha256':BASE_PIN,'guard_sha256':sha(guard),'adapter_sha256':sha(Path(__file__)),'policy':{'memory_cap_GiB':a.memory_gib,'owned_workspace_cap_GiB':a.workspace_gib,'whole_owned_runtime_cap_GiB':288,'fresh_RAM_min_bytes':minimum_ram,'independent_free_disk_min_bytes':2**40,'host_RAM_reserve_GiB':256,'already_owned_workspace_is_not_charged_twice':True,'accepted_prefix_files_must_be_immutable':True},'actual_child_workspace':str(workspace),'state':str(state),'executes_shell':False,'deletes_files':False}
    (state/'PREPARED.json').write_text(json.dumps(receipt,indent=2)+'\n')
    if a.execute:
        q=subprocess.run(argv,capture_output=True,text=True)
        (state/'LAUNCH.stdout').write_text(q.stdout);(state/'LAUNCH.stderr').write_text(q.stderr)
        need(q.returncode==0,'owned unit launch failed; exact evidence retained')
        print('LAUNCHED_RESOURCE_GUARDED_COMMAND_NOT_MATHEMATICAL_ACCEPTANCE',unit)
    else:print(receipt['status'])

if __name__=='__main__':main()
