"""Only allow pure orchestration and the two private controller callbacks."""
import json,sys
def strict(pairs):
 d={}
 for key,v in pairs:
  if key in d: raise ValueError
  d[key]=v
 return d
try:
 data=sys.stdin.buffer.read(1024*1024+1)
 if len(data)>1024*1024:raise ValueError
 obj=json.loads(data,object_pairs_hook=strict)
 if obj['hook_event_name']!='PreToolUse' or not isinstance(obj.get('tool_name'),str):raise ValueError
 name=obj['tool_name']
 if name in ('compute','paper_request','exec','wait'):print('{}')
 else:print(json.dumps({'hookSpecificOutput':{'hookEventName':'PreToolUse','permissionDecision':'deny','permissionDecisionReason':'Only the offline computation and private paper interfaces are authorized.'}}))
except Exception:
 sys.stderr.write('Unrecognized tool call denied.\n')
 sys.exit(2)
