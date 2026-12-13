"""Overall semantic completion checker. Exit 0 only for verified closure, 2 for open work."""
from collections import Counter
from pathlib import Path
import csv
import json
import os
import subprocess
import sys

import scope

HERE = Path(__file__).resolve().parent
FROZEN = '27a6c424'
OPEN = {'OPEN','IN_PROGRESS','BLOCKED'}
PROVED = {'PROVED_EQUIVALENCE','PROVED_REFINEMENT','PROVED_DISCREPANCY','PROVED_UNSUPPORTED'}


def check():
    frozen = json.loads(subprocess.check_output(
        ['git','show',f'{FROZEN}:isa_research/semantic_closure/SCOPE.json'],cwd=HERE))
    spec = json.loads((HERE/'SCOPE.json').read_text())
    if spec != json.loads(json.dumps(scope.make())) or spec != frozen:
        raise ValueError('scope differs from its original inventory or the committed freeze')
    with (HERE/'obligations.csv').open() as file:
        rows=list(csv.DictReader(file))
    required=spec['obligations']
    if len(rows)!=len(required) or {r['id'] for r in rows}!=required.keys():
        raise ValueError('duplicate, omitted, or unknown original obligation')
    progress=Counter()
    for row in rows:
        key,status=row['id'],row['status']
        gate=required[key]['gate']
        if not row['owner'] or status not in OPEN|PROVED:
            raise ValueError(f'invalid owner or status at {key}')
        if status in PROVED:
            # The checked results in this revision settle strict subclaims of the
            # frozen rows. Each future whole-row promotion requires a dedicated
            # verifier of its exact type, domains, complements and source edges.
            raise ValueError(f'{key} has no registered whole-row proof validator')
        if not row['remaining']:
            raise ValueError(f'missing open remainder at {key}')
        if status=='IN_PROGRESS':
            for evidence in row['evidence'].split('|'):
                path=HERE/evidence.split('#')[0]
                if not path.is_file() or HERE not in path.resolve().parents:
                    raise ValueError(f'missing partial evidence for {key}: {evidence}')
        progress[gate]+=1
    if set(progress)!=set(scope.GATES):
        raise ValueError('a required gate is absent')
    return progress


if __name__=='__main__':
    try:
        status=check()
        if sys.argv[1:]==['--replay']:
            subprocess.run(['bash',str(HERE/'replay.sh')],check=True)
        elif sys.argv[1:]:
            raise ValueError('usage: verify.py [--replay]')
        print('INCOMPLETE. Unresolved obligations by gate: '+
              ', '.join(f'{k} {v}' for k,v in sorted(status.items())))
        sys.exit(2)
    except (OSError,ValueError,KeyError,subprocess.SubprocessError) as err:
        print(f'invalid evidence: {err}',file=sys.stderr)
        sys.exit(1)
