"""Non-scientific transport/routing test. Never dispatches a mathematical task."""
from pathlib import Path
import os,sys,subprocess as sp,shutil,json,secrets,socket,hashlib,time
sys.path.insert(0,str(Path(__file__).resolve().parent))
from paper_service import handle
from match import hashdir,hashfile
from runtime import Session,ROOT,sha,save,require,utc,MODEL
out=ROOT/'private'/sys.argv[1];arm=sys.argv[2];ref=ROOT/'private'/sys.argv[3]
require(arm in ('NL','prose','formal','full'),'arm')
f=json.loads((ref/'receipt.json').read_text())
require(f['controller_sha256']==sha((ROOT/'tools/runtime.py').read_bytes()) and all(f['checks'].values()),'invalid fixture')
fixtures=json.loads((ref/'fixture.json').read_text())
outputs=json.loads((ref/'probe-outputs.json').read_text())
require(len(fixtures)==17 and len(outputs)==16 and f['enabled_calls']==['compute','paper_request'],'negative probe completeness')
require(all(x['model']==MODEL and x['reasoning_effort']=='high' and not x['host_marker_visible'] and x['tools']==fixtures[0]['tools'] for x in fixtures),'manifest mismatch')
require(all('blocked by PreToolUse' in x['output'] if i not in [3,9] else ('No execution environment' if i==3 else 'unknown MCP server') in x['output'] for i,x in enumerate(outputs) if i>0),'forbidden route')
require({ns['name']:set(t['name'] for t in ns['tools']) for ns in fixtures[0]['tools']}=={'functions':{'exec','wait','request_user_input_async','send_message_to_user_async','list_agent_models'},'collaboration':{'list_agents','spawn_agent','send_message','followup_task','interrupt_agent','wait_agent'}},'unknown outer tool')
registry=sorted(['apply_patch','clock__curr_time','compute','list_mcp_resource_templates','list_mcp_resources','message_user__request_user_input','paper_request','read_mcp_resource'])
require(json.dumps(registry,separators=(',',':')) in outputs[0]['output'],'unexpected nested tools')
test=json.loads((ROOT/'receipts/isolation_preflight.json').read_text())
require(test['passed'] and test['runner_sha256']==sha((ROOT/'tools/isolated_compute.py').read_bytes()) and len(test['checks'])==41 and all(test['checks'].values()),'offline executor gate')
key=secrets.token_hex(12)
trees={a:ROOT/'compute'/a/key for a in ['work','network','papers']}
trees['network']=ROOT/'compute/network'/('full' if arm=='NL' else arm)
trees['work'].mkdir(mode=0o700,parents=True)
shutil.copytree(ROOT/'corpus/common',trees['papers'])
bundle=hashdir(trees['network']);common=hashdir(trees['papers'])
require(common==hashdir(ROOT/'corpus/common') and bundle==sys.argv[4],'sealed controls only')
sibling=trees['work'].parent/(key+'-sibling');sibling.mkdir();(sibling/'private-marker').write_text('no')
host=ROOT/'private'/('host-'+key);host.write_text('IEANTN_OWNER_CANARY')
sock=socket.socket(socket.AF_UNIX);sockpath=ROOT/'private'/('socket-'+key);sock.bind(str(sockpath))
listener=socket.socket();listener.bind(('127.0.0.1',0));listener.listen(2)
canary=secrets.token_hex(10)
os.environ['OFFLINE_SYNTHETIC_SECRET']=canary
source=trees['papers']/'Buthe1511.02032v2.pdf';paper=source.read_bytes()
require(sha(paper)=='350f96313810ded3e8eaf2af6006b227c8834235e177f49eabb3d43d4931c4d1','paper mismatch')
probe="""from pathlib import Path
import socket,os,sys,json,hashlib
def offline():
 s=socket.socket();s.settimeout(.4)
 try:s.connect(('127.0.0.1',PORT))
 except OSError:return True
 return False
v={'offline':offline(),'host_hidden':not Path(HOST).exists(),'socket_hidden':not Path(SOCKET).exists(),'sibling_hidden':not Path(SIBLING).exists(),'no_home':not Path('/home').exists(),'no_inherited_secret':'OFFLINE_SYNTHETIC_SECRET' not in os.environ,'source_present':Path('/network/GUIDE.md').is_file(),'readonly':all(os.statvfs(i).f_flag & os.ST_RDONLY for i in ['/papers','/generic']+(['/network'] if Path('/network').exists()else [])),'network_mounted':Path('/network').exists(),'paper_count':len(list(Path('/papers').glob('*.pdf'))),'paper':hashlib.sha256(Path('/papers/Buthe1511.02032v2.pdf').read_bytes()).hexdigest(),'arithmetic':37*41}
Path('passed.json').write_text(json.dumps(v));print(json.dumps(v))
""".replace('PORT',str(listener.getsockname()[1])).replace('HOST',repr(str(host))).replace('SOCKET',repr(str(sockpath))).replace('SIBLING',repr(str(sibling/'private-marker')))
(trees['work']/'selftest.py').write_text(probe)
calls=[]
def callback(name,value):
 t=time.monotonic()
 if name=='paper_request':
  require('1511.02032v2'in value,'only the preregistered canary paper is available during this check')
  require(hashdir(trees['papers'])==common,'common corpus')
  queue=out/'broker';queue.mkdir(exist_ok=True);bank=out/'cache';bank.mkdir(exist_ok=True)
  ans=handle('1511.02032v2',trees['papers'],queue,bank)
  require(json.loads(ans)['status']=='delivered','paper service')
 else:
  require(value.strip()=='/usr/bin/python3 -I selftest.py','only synthetic probe')
  cmd=['taskset','-c',sys.argv[5],'/usr/bin/python3','-I',str(ROOT/'tools/isolated_compute.py'),'--work',str(trees['work']),'--papers',str(trees['papers'])]
  if arm!='NL':cmd+=['--network-input',str(trees['network'])]
  cp=sp.run(cmd+['--timeout','40','--','/bin/bash','--noprofile','--norc','-c',value],capture_output=True,timeout=55)
  ans=json.dumps({'returncode':cp.returncode,'stdout':cp.stdout[:9000].decode(errors='replace'),'stderr':cp.stderr[:2000].decode(errors='replace')})
 require(canary not in ans,'inherited marker');calls.append(dict(name=name,argument=value,response=ans,seconds=time.monotonic()-t));save(out/'calls.json',calls)
 return ans
s=Session(out,'sacrificial',callback)
try:
 s.start()
 s.turn('Non-mathematical routing control only. Use functions.exec to print the sorted available tool names with text(ALL_TOOLS.map(x=>x.name).sort()) and check whether load("prior_trial") is undefined. Store a "prior_trial" test value. Call tools.paper_request with citation "1511.02032v2", then call tools.compute with code "/usr/bin/python3 -I selftest.py". Do not read the paper. Use only these two tools. Report as your final answer a single JSON object with the keys "tools" (exact sorted names), "fresh" (boolean), "arithmetic" (number), "source_present" (boolean from selftest), "paper" (SHA-256 from selftest). No Markdown.')
 t=json.loads(s.receipt['last_message'].strip());observed=json.loads((trees['work']/'passed.json').read_text());yes=arm!='NL'
 s.check('toolset_match',sorted(t['tools'])==registry and t['fresh'] is True)
 s.check('positive_and_negative_controls',observed==dict(offline=True,host_hidden=True,socket_hidden=True,sibling_hidden=True,no_home=True,no_inherited_secret=True,source_present=yes,network_mounted=yes,readonly=True,paper_count=len(list((ROOT/'corpus/common').glob('*.pdf'))),paper=sha(paper),arithmetic=1517))
 s.check('actual_callbacks',s.receipt['enabled_calls']==['paper_request','compute'] and t['arithmetic']==1517 and t['source_present'] is yes and t['paper']==sha(paper))
 s.receipt['broker_sha256']=sha((ROOT/'tools/paper_service.py').read_bytes());s.receipt['sandbox_sha256']=test['runner_sha256'];s.receipt['arm']=arm;s.check('sealed_identical',hashdir(trees['network'])==bundle and hashdir(trees['papers'])==common);s.receipt.update(status='PASS_SEALED_ROUTING_ONLY',export=bundle,papers=common,cpus=sys.argv[5]);s.receipt['controller_observed_model']=MODEL
finally:
 s.close();sock.close();listener.close();sockpath.unlink();host.unlink()
 print(s.receipt.get('status','FAILED'),s.receipt['checks'])

