"""Neutral no-auth provider exercising the actual four assigned runtimes."""
import json
from pathlib import Path
import time


def handler(base, mode):
    class ActualAssignedRuntime(base):
        def do_POST(self):
            import shlex
            data = json.loads(self.rfile.read(int(self.headers['Content-Length'])))
            self.server.requests.append(data)
            n = len(self.server.requests)
            if n == 1:
                script = Path(__file__).with_name('fixture_worker.py').read_text().replace(
                    "'__ASSIGNED_CONDITION__'", repr(mode), 1)
                arguments = {'cmd': '/usr/bin/python3.10 -I -B -c ' + shlex.quote(script),
                    'shell': '/bin/bash', 'login': False, 'yield_time_ms': 30000,
                    'max_output_tokens': 2000}
                offered = {t.get('name'): t.get('type') for t in data.get('tools', [])}
                if offered.get('exec_command') == 'function':
                    item = {'id': 'fixture-call', 'type': 'function_call', 'call_id': 'fixture-call',
                            'name': 'exec_command', 'arguments': json.dumps(arguments)}
                else:
                    item = {'id': 'fixture-call', 'type': 'custom_tool_call', 'call_id': 'fixture-call',
                            'name': 'exec', 'namespace': 'functions',
                            'input': 'text(await tools.exec_command(' + json.dumps(arguments) + '));'}
            else:
                item = {'id': 'final', 'type': 'message', 'role': 'assistant', 'status': 'completed',
                        'content': [{'type': 'output_text',
                                     'text': 'NEUTRAL_ASSIGNED_RUNTIME_FIXTURE_COMPLETE',
                                     'annotations': []}]}
            response = {'id': 'fixture' + str(n), 'object': 'response', 'created_at': int(time.time()),
                'model': data['model'], 'status': 'completed', 'output': [item],
                'usage': {'input_tokens': 7, 'output_tokens': 3, 'total_tokens': 10,
                          'output_tokens_details': {'reasoning_tokens': 1}}}
            events = [
                {'type': 'response.created', 'response': {**response, 'status': 'in_progress', 'output': []}},
                {'type': 'response.output_item.added', 'output_index': 0, 'item': item},
                {'type': 'response.output_item.done', 'output_index': 0, 'item': item},
                {'type': 'response.completed', 'response': response}]
            payload = ''.join('event: ' + e['type'] + '\ndata: ' + json.dumps(e) + '\n\n'
                              for e in events).encode()
            self.send_response(200)
            self.send_header('Content-Type', 'text/event-stream')
            self.send_header('Content-Length', str(len(payload)))
            self.end_headers()
            self.wfile.write(payload)
    return ActualAssignedRuntime
