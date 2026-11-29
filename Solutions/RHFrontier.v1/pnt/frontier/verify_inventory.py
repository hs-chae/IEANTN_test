#!/usr/bin/env python3
# Copyright (c) 2026 IEANTN contributors. Apache-2.0; see LICENSE.
# Authors: IEANTN RH frontier research team
"""Reconcile the frozen full canonical inventory with actual written sources.

No mathematical proof, source review, or Pareto-optimality acceptance is inferred
from a successful identity check. Additional release nodes remain a separate delta.
"""
from pathlib import Path
from collections import Counter
import argparse
import csv
import hashlib
import importlib.util
import json
import os
import re
import sys
import yaml

HERE = Path(__file__).resolve().parent

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(path):
    need(path.is_file() and not path.is_symlink(), 'Missing or aliased input: '+str(path))
    return hashlib.sha256(path.read_bytes()).hexdigest()

def load(path):
    def pairs(items):
        value = {}
        for key, item in items:
            need(key not in value, 'Duplicate JSON key: '+key)
            value[key] = item
        return value
    def bad(value):
        raise ValueError('Nonfinite JSON: '+value)
    return json.loads(path.read_bytes(), object_pairs_hook=pairs, parse_constant=bad)

def main():
    ap = argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--research-root', type=Path, required=True)
    ap.add_argument('--upstream-root', type=Path, required=True)
    ap.add_argument('--out', type=Path, required=True)
    a = ap.parse_args()
    need(not os.path.lexists(a.out), 'Fresh verification receipt required')
    data = load(HERE/'OWNER_PNT_FRONTIER.json')
    spec = importlib.util.spec_from_file_location('readonly_public_inventory',HERE.parent/'inventory.py')
    inv = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(inv)
    roots = {'research_checkout':a.research_root, 'live_upstream_reference':a.upstream_root}
    known = set()
    found = set()
    formulas = {}
    for m in data['modules']:
        root = roots[m['snapshot']]
        source = root/m['source']
        metadata = root/m['metadata']
        need(sha(source)==m['source_sha256'] and sha(metadata)==m['metadata_sha256'],
             'Frozen source/YAML mismatch: '+m['snapshot']+':'+m['node'])
        y = yaml.safe_load(metadata.read_text())
        need(y['node']['id']==m['node'], 'Canonical node identity mismatch')
        full = source.read_text()
        clean = inv.code_only(full)
        matches = list(inv.DECL.finditer(clean))
        declarations = {}
        for i,v in enumerate(matches):
            need(v.group(1) not in declarations, 'Ambiguous written declaration')
            end = matches[i+1].start() if i+1<len(matches) else len(clean)
            text = re.split(r'(?m)^end(?:\s|$)',clean[v.start():end],maxsplit=1)[0].rstrip()
            declarations[v.group(1)] = (full[:v.start()].count('\n')+1,text)
        known.add((m['snapshot'],m['source']))
        for c in y.get('conclusions',[]):
            short = c['declaration'].rsplit('.',1)[-1]
            need(short in declarations, 'Missing source for canonical clause')
            line,text = declarations[short]
            key = (m['snapshot'],m['source'],line,c['declaration'])
            need(key not in found, 'Written-identity collapse')
            found.add(key)
            formulas[key] = text
    recorded = set()
    for r in data['rows']:
        key = (r['snapshot'],r['file'],r['line'],r['declaration'])
        need(key not in recorded, 'Repeated table written identity')
        recorded.add(key)
        need(formulas.get(key)==r['formula_and_exact_domains_and_quantifiers_lean'],
             'Actual literal formula/domain/quantifier mismatch')
    need(found==recorded, 'Frozen canonical-clause coverage mismatch')
    written = list(csv.DictReader((HERE/'OWNER_PNT_FRONTIER.csv').open()))
    quantitative = [r for r in data['rows'] if r['in_requested_quantitative_table']]
    need(len(written)==len(quantitative), 'Quantitative CSV row mismatch')
    for row, expected in zip(written,quantitative):
        for key, value in row.items():
            if key=='comparison_cards':
                need(json.loads(value)==expected[key], 'CSV comparison list mismatch')
            else:
                need(value==str(expected[key]), 'CSV field mismatch: '+key)
    additional = []
    for snapshot, root in roots.items():
        for meta in (root/'IEANTN/Nodes').glob('*/v*/formalization.yaml'):
            rel = str((meta.parent/'Conclusions.lean').relative_to(root))
            if (snapshot,rel) not in known:
                y = yaml.safe_load(meta.read_text())
                additional.append({'snapshot':snapshot,'node':y['node']['id'],
                    'clauses':len(y.get('conclusions',[])),
                    'status':'ADDITIONAL_RELEASE_NOT_SILENTLY_ADDED_TO_FROZEN_TABLE'})
    result = dict(status='PASS_FROZEN_WRITTEN_SOURCE_FORMULAS_SCOPE_AND_CSV_IDENTITIES',
        mathematical_source_audit_or_optimality_acceptance=False,
        all_frozen_canonical_clauses=len(found),quantitative_rows=len(written),
        actual_frozen_scope_counts=data['counts'],additional_release_modules=additional,
        complete_current_metadata_universe=len(additional)==0,
        python_optimization_mode=sys.flags.optimize,checker_sha256=sha(Path(__file__)),
        table_sha256=sha(HERE/'OWNER_PNT_FRONTIER.json'))
    tmp = a.out.with_name('.'+a.out.name+'.pending')
    tmp.write_text(json.dumps(result,indent=2)+'\n')
    os.link(tmp,a.out)
    tmp.unlink()
    print(json.dumps({k:v for k,v in result.items() if k!='actual_frozen_scope_counts'}))

if __name__=='__main__':
    main()
