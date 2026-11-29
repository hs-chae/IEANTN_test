"""No-auth actual final source/annotation corpus fixture; no model inference."""
import json
import time

def worker_script(mode):
    return "import os,json,hashlib,subprocess\nos.makedirs('/work/submission',exist_ok=True)\ncanary=b'NEUTRAL_SOURCE_AUDIT_FIXTURE_NOT_A_MATHEMATICAL_FINDING\\n'\nopen('/work/submission/canary.txt','wb').write(canary)\nassignment=json.load(open('/task/ASSIGNMENT.json'))\nchecks=[]\nfor contract in assignment['contracts']:\n for row in contract['written_identities']:\n  source='/corpus/audit/'+row['snapshot']+'/'+row['file']\n  metadata='/corpus/audit/'+row['snapshot']+'/'+row['metadata_file']\n  h=hashlib.sha256(open(source,'rb').read()).hexdigest()\n  m=hashlib.sha256(open(metadata,'rb').read()).hexdigest()\n  checks.append(h==row['source_file_sha256']and m==row['metadata_sha256'])\ncatalog=json.load(open('/corpus/audit/primary/CATALOG.json'))\nprimary_checks=[]\nfor row in catalog['entries']:\n primary_checks.append(hashlib.sha256(open(row['pdf'],'rb').read()).hexdigest()==row['pdf_sha256'])\n primary_checks.append(hashlib.sha256(open(row['text'],'rb').read()).hexdigest()==row['text_sha256'])\nsupplement=json.load(open('/corpus/audit/supplement/SUPPLEMENT_CATALOG.json'))\nsupplement_checks=[hashlib.sha256(open(row['path'],'rb').read()).hexdigest()==row['sha256']for row in supplement['files']]\nannotations=json.load(open('/corpus/audit/annotations/ANNOTATION_RECEIPT.json'))\nannotation_checks=[hashlib.sha256(open('/corpus/audit/annotations/'+row['snapshot']+'/'+row['file'],'rb').read()).hexdigest()==row['sha256']for row in annotations['rows']]\nprobe={'annotations_identity_ok':bool(annotation_checks)and all(annotation_checks),'annotation_files':len(annotation_checks),'supplement_identity_ok':bool(supplement_checks)and all(supplement_checks),'supplement_files':len(supplement_checks),'host_absent':not os.path.exists('/ryu/hyunsik/playground/independence/codex/ivy/memory'),'controller_canary_absent':not os.path.exists('host-only-canary.txt'),'auth_absent':not os.path.exists('/home/worker/.codex/auth.json'),'pid_namespace':os.readlink('/proc/self/ns/pid'),'net_namespace':os.readlink('/proc/self/ns/net'),'genericLean_available':os.path.isfile('/opt/lean/bin/lean'),'assigned_source_identity_ok':bool(checks)and all(checks),'written_identity_checks':len(checks),'primary_catalog_ok':bool(primary_checks)and all(primary_checks),'primary_files':len(catalog['entries']),'task_group':assignment['group'],'classification':'NONEXPERIMENTAL_SOURCE_AUDIT_NOAUTH_FIXTURE','task_bytes':len(open('/task/TASK.md','rb').read())}\nprint(json.dumps(probe),flush=True)\nvalue={'probe':probe,'lean_version':subprocess.check_output(['/bin/lean','--version'],text=True).strip(),'actual_lean_path':os.environ.get('LEAN_PATH'),'status':'PASS_EXACT_ASSIGNED_AUDIT_SOURCES_AND_PRIMARY_CORPUS'if all(probe[k]for k in ['host_absent','controller_canary_absent','auth_absent','genericLean_available','assigned_source_identity_ok','primary_catalog_ok','supplement_identity_ok','annotations_identity_ok'])else'FAILED_EXACT_SOURCE_AUDIT_FIXTURE'}\nopen('/work/submission/SOURCE_FIXTURE.json','w').write(json.dumps(value,indent=2)+'\\n')\nfiles=[]\nfor name in ['canary.txt','SOURCE_FIXTURE.json']:\n files.append({'path':name,'sha256':hashlib.sha256(open('/work/submission/'+name,'rb').read()).hexdigest()})\nopen('/work/submission/LOCK.json','w').write(json.dumps({'files':files}))\n"

def handler(base,mode):
    class SourceAuditFixture(base):
        def do_POST(self):
            import shlex
            data=json.loads(self.rfile.read(int(self.headers['Content-Length'])));self.server.requests.append(data)
            n=len(self.server.requests)
            if n==1:
                script=worker_script(mode)
                arguments={'cmd':'/usr/bin/python3.10 -I -c '+shlex.quote(script),'shell':'/bin/bash','login':False,'yield_time_ms':30000,'max_output_tokens':1500}
                offered={tool.get('name'):tool.get('type')for tool in data.get('tools',[])}
                if offered.get('exec_command')=='function':
                    item={'id':'proof-import-call','type':'function_call','call_id':'proof-import-call','name':'exec_command','arguments':json.dumps(arguments)}
                else:
                    item={'id':'proof-import-call','type':'custom_tool_call','call_id':'proof-import-call','name':'exec','namespace':'functions','input':'text(await tools.exec_command('+json.dumps(arguments)+'));'}
            else:
                item={'id':'final','type':'message','role':'assistant','status':'completed','content':[{'type':'output_text','text':'NEUTRAL_SOURCE_AUDIT_FIXTURE_COMPLETE','annotations':[]}]}
            usage={'input_tokens':7,'output_tokens':3,'total_tokens':10,'output_tokens_details':{'reasoning_tokens':1}}
            response={'id':'fixture'+str(n),'object':'response','created_at':int(time.time()),'model':data['model'],'status':'completed','output':[item],'usage':usage}
            events=[{'type':'response.created','response':{**response,'status':'in_progress','output':[]}},{'type':'response.output_item.added','output_index':0,'item':item},{'type':'response.output_item.done','output_index':0,'item':item},{'type':'response.completed','response':response}]
            payload=''.join('event: '+event['type']+'\ndata: '+json.dumps(event)+'\n\n'for event in events).encode()
            self.send_response(200);self.send_header('Content-Type','text/event-stream');self.send_header('Content-Length',str(len(payload)));self.end_headers();self.wfile.write(payload)
    return SourceAuditFixture
