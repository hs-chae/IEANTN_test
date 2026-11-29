#!/usr/bin/env python3
"""Prepare six NONEXPERIMENTAL offline source audits; never start inference."""
import collections
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
D = Path('/data/ivy-rh-frontier-20261128')
DATA = D / 'pnt/source-audit'
BASE = Path('/data/ivy-rh080-next-20261125/network')
UP = D / 'upstream-reference-e25e/source'
R = D / 'network'

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        for block in iter(lambda: f.read(2**20), b''):
            h.update(block)
    return h.hexdigest()

def pin(path):
    return {'path': str(path), 'sha256': sha(path)}

def save(path, data):
    path = Path(path)
    need(not path.exists(), 'Fresh preparation output required: ' + str(path))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + '\n')

def tree(root, destination):
    files = []
    for parent, dirs, names in os.walk(root, followlinks=False):
        for name in sorted(dirs + names):
            p = Path(parent) / name
            need(not p.is_symlink(), 'No source snapshot symlinks')
            if p.is_file():
                files.append({'path': p.relative_to(root).as_posix(),
                              'bytes': p.stat().st_size, 'sha256': sha(p)})
    save(destination, {'root': str(root), 'files': sorted(files, key=lambda r:r['path'])})
    return pin(destination)

def copy_source(snapshot, origin):
    dst = DATA / 'corpus' / snapshot
    need(not dst.exists(), 'Fresh source snapshot required')
    dst.mkdir(parents=True)
    command = ['/ryu/hyunsik/.nvm/versions/node/v20.20.0/lib/node_modules/@openai/codex/node_modules/@openai/codex-linux-x64/vendor/x86_64-unknown-linux-musl/codex-path/rg', '--files', '--hidden', '--no-ignore', '-g', '*.lean',
               '-g', '*.yaml', '-g', '*.c', '-g', '*.cpp', '-g', '*.cu', '-g', '*.h',
               '-g', '!**/.lake/**', '-g', '!**/.git/**', '-g', '!**/node_modules/**',
               '-g', '!**/evidence/**', '-g', '!**/reports/**', '-g', '!**/exposure/**',
               '-g', '!**/ablation/**', '-g', '!**/coordinator-private/**']
    roots = [origin / 'IEANTN', origin / 'Solutions']
    roots = [str(p) for p in roots if p.is_dir()]
    result = subprocess.run(command + roots, capture_output=True, text=True, timeout=90)
    need(result.returncode in (0, 1), 'Source enumeration failed')
    records = []
    for raw in result.stdout.splitlines():
        src = Path(raw)
        rel = src.relative_to(origin)
        # Experimental task packets, evaluation/report data and current campaign are absent.
        parts = {p.lower() for p in rel.parts}
        if any('exposure' in p or 'ablation' in p or 'coordinator' in p for p in parts):
            continue
        if 'RHFrontier.v1' in rel.parts:
            continue
        target = dst / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, target)
        records.append({'file': rel.as_posix(), 'origin_sha256': sha(src),
                        'copied_sha256': sha(target)})
    save(DATA / 'source_copy_receipts' / (snapshot + '.json'), {
        'status':'EXACT_ENUMERATED_MATHEMATICAL_SOURCE_SNAPSHOT_NOT_A_SOURCE_AUDIT',
        'origin':str(origin), 'files':records,
        'selection':'All mathematical Lean/C/C++/CUDA/header and registry YAML files under IEANTN and Solutions; explicit exclusions listed in prepare_audits.py. No report, evidence, task, transcript or outcome JSON. Inherited experimental-family directory names containing exposure/ablation/coordinator omitted; a required omitted mathematical construction must remain pending and be requested explicitly, never treated as source absence.'})
    return dst

def primary_corpus():
    import fitz
    destination = DATA / 'corpus/primary'
    need(not destination.exists(), 'Fresh primary corpus required')
    destination.mkdir(parents=True)
    candidates = json.loads((DATA / 'PRIMARY_CANDIDATE_FILES_v1.json').read_text())
    unique = {}
    rejected = []
    for row in candidates:
        path = Path(row['path']); text = str(path)
        allowed = any(s in text for s in ['/sources/', '/literature/', '/evidence/primary/', '/independent_audit/'])
        forbidden = any(s in text for s in ['/figures/', '/gate-tests/', '/coordinator-private/',
                         '/bundle-stage', '/artifact-extracted', '/.report-libraries/', '/adversarial_math/'])
        if not allowed or forbidden:
            rejected.append(text)
            continue
        digest = sha(path)
        if digest in unique:
            unique[digest]['original_locations'].append(text)
            continue
        try:
            doc = fitz.open(path)
            need(doc.page_count > 0, 'Empty PDF')
            first = doc[0].get_text()
            full = '\n'.join('\n===== PDF PAGE ' + str(i+1) + ' =====\n' +
                             page.get_text() for i,page in enumerate(doc))
            name = digest[:16]
            shutil.copyfile(path, destination / (name + '.pdf'))
            (destination / (name + '.txt')).write_text(full)
            unique[digest] = {'id':name, 'pdf_sha256':digest, 'pages':len(doc),
                'first_page_text':first[:6000], 'original_locations':[text],
                'pdf':'/corpus/audit/primary/' + name + '.pdf',
                'text':'/corpus/audit/primary/' + name + '.txt',
                'text_sha256':sha(destination / (name+'.txt')),
                'extraction':'PyMuPDF '+str(fitz.VersionBind)+' get_text per page; extraction is an aid, PDF is authoritative. Bibliographic matching is a worker obligation; filenames and inherited admission labels are not source identity proofs.'}
            doc.close()
        except Exception as error:
            rejected.append({'path':text,'error':str(error)})
    catalog = {'status':'PINNED_PRIMARY_PDF_CORPUS_NOT_A_COMPLETED_BIBLIOGRAPHIC_MATCH',
               'entries':list(unique.values()), 'extractor_version':fitz.VersionBind,
               'no_research_reports_or_experimental_outcomes':True}
    save(destination/'CATALOG.json',catalog)
    save(DATA/'PRIMARY_CORPUS_PREPARATION_v1.json', {'accepted_unique_pdf_files':len(unique),
         'pdf_bytes':sum((destination/(v['id']+'.pdf')).stat().st_size for v in unique.values()),
         'excluded_paths_or_fetch_failures':rejected,
         'not_source_absence':'A source is missing only after checking the complete corpus and named claim; a filename/title hit is a candidate, not accepted matching.'})
    return destination

def main():
    need(not (DATA/'controller-v1').exists(), 'Fresh controller preparation required')
    snapshots={'selected':copy_source('selected', BASE), 'upstream':copy_source('upstream', UP)}
    primary=primary_corpus()
    selected=json.loads((D/'pnt/REGISTERED_NODE_CENSUS_v1.json').read_text())['rows']
    upstream=json.loads((D/'pnt/UPSTREAM_REGISTERED_CENSUS_v1.json').read_text())['rows']
    contracts={}
    for snapshot,rows in [('selected',selected),('upstream',upstream)]:
        for row in rows:
            actual=snapshots[snapshot]/row['file']
            need(sha(actual)==row['source_file_sha256'], 'Census identity differs from copied source')
            meta=snapshots[snapshot]/row['metadata_file']
            need(sha(meta)==row['metadata_sha256'], 'Census metadata differs from copied source')
            key=(row['file'],row['declaration'])
            value=contracts.setdefault(key,{'contract_key':list(key),'written_identities':[]})
            value['written_identities'].append({'snapshot':snapshot, **row,
              'source_mount':'/corpus/audit/'+snapshot})
    need(len(contracts)==606 and sum(len(v['written_identities'])for v in contracts.values())==742,
         'Exact 535 selected +207 upstream /606 unique contract population required')
    by_family=collections.defaultdict(list)
    for value in contracts.values():
        family=value['contract_key'][1].split('.')[0]
        by_family[family].append(value)
    groups=[[]for _ in range(6)]
    for family,values in sorted(by_family.items(),key=lambda item:(-len(item[1]),item[0])):
        index=min(range(6),key=lambda i:sum(len(x['written_identities'])for x in groups[i]))
        groups[index].extend(sorted(values,key=lambda v:v['contract_key']))
    protocol={'schema':'RH_FRONTIER_NONEXPERIMENTAL_SOURCE_AUDIT_V1',
      'classification':'NONEXPERIMENTAL source provenance/contract review; no exposure treatment, outcome, causal inference or mathematical proof acceptance',
      'no_ramanujan':True,'population':{'selected_rows':535,'upstream_rows':207,'unique_contracts':606,'written_identity_rows':742},
      'selection_author':'/root/frontier_pnt; complete registered non-Ramanujan conclusion population frozen from current selected885 source and independently live-checked upstream e25 snapshot. No old sorry CSV or local citation filter.',
      'model':{'alias':'gpt-6.2-sol','reasoning_effort':'high','live_catalog_required_before_each_research_thread':True},
      'budgets':{'output_token_admission':64000,'active_wall_seconds':2400,'executor_operations':400,
         'max_responses':192,'cpus':4,'memory_gib':64,'scratch_gib':12,'max_concurrent_trials':3,
         'host_available_RAM_reserve_gib':256,'aggregate_scratch_cap_gib':300,
         'per_response_max_output_tokens':None},
      'review':'Six audit proposals require independent source/claim acceptance and every proposed finding a second independent current-source pass. No output auto-promoted.'}
    save(HERE/'PROTOCOL.json',protocol)
    trees={name:tree(path,DATA/'controller-v1/trees'/f'{name}.json')for name,path in {**snapshots,'primary':primary}.items()}
    save(HERE/'CORPUS_MANIFEST.json',{'root':str(DATA/'corpus'),'trees':trees,
      'source_pins':{'selected':'885fe8681ffc986305a703297bdaebbdcb1b00d5','upstream':'e25e4f8ac0da83e02286f835b9c10e9310b4097d'},
      'no_exposure_outcomes_or_private_context':True})
    base=json.loads((R/'Solutions/RHExposureStudy.v1/protocol/runtime-NL_RH.json').read_text())
    mounts=[x for x in base['mounts']if x['role']in ['generic','toolchain']]
    mounts += [{'role':'literature'if name=='primary'else'mathematical_source',
       'target':'/corpus/audit/'+name,'source':str(path),'manifest':trees[name]}
       for name,path in {**snapshots,'primary':primary}.items()]
    task='''# NONEXPERIMENTAL source-first mathematical contract audit

Audit EVERY assigned contract in ASSIGNMENT.json. Preserve every written (snapshot,file,line,fully qualified name) identity, including both source snapshots when a declaration moved. This is provenance/contract review, not a prospective experiment, new mathematical discovery campaign, or proof acceptance. Read original full Lean module + YAML attribution, their enclosing sections and source-owned definitions, and actual mathematical proof-bearing uses. YAML is the supplied Blueprint correspondence; the canonical snapshot has no separate traditional Blueprint archive. Do not invent a Blueprint label.

For each contract: (1) explain the actual Lean proposition and Blueprint/YAML correspondence; (2) identify the exact named primary source and read its original theorem/lemma/equation/table/proof passage, transcribe formula/hypotheses/domain/constants/endpoints; (3) compare contracts and concrete actual uses. A module/paper family is a provenance candidate even with no local citation. A declaration-local citation window cannot prove internal status. Internal derived mathematical formulas can use separately named published inputs without themselves being paper statements: inspect and record their actual source-owned construction. Do not silently classify an attributed wrapper as internal, and do not pretend a missing PDF is an absent source claim. State the source claim that is recoverable first, then the exact unavailable detail.

All original PDF files and page-separated text are indexed by /corpus/audit/primary/CATALOG.json. Filenames, old admission directories and PDF text extraction are candidate lookup aids, not source proofs. Inspect exact document title/version/statement and original locator. No previous audit conclusion is supplied. Pure baseline mathematical Lean/C/C++/CUDA/header sources, registry YAML and upstream mathematical sources are read-only under /corpus/audit/{selected,upstream}; experimental packets/outcomes/transcripts are absent. Omitted construction sources require a pending verdict, not a claim of no source.

Use exact verdicts external_verified, internal_verified, pending_primary_source_locator, pending_full_provenance_census. Never call compiler metadata, numerical samples, a successful status or your own judgment a proof of an external theorem. Keep RH, QRH and GRH distinct, principal-value li and Li2 offsets exact, closed/open endpoints and multiplicities exact. Harmless totalized definitions outside a proved source domain are aligned conventions, not material mismatches. PV means actual external C/C++/CUDA source-to-model, semantics, correctness, numerical output and mathematical consumer; ordinary native/kernel/certificate checking is not source-first PV.

Save /work/submission/ledger_delta.json early and regularly. It is an object {"classification":"NONEXPERIMENTAL_AUDIT_PROPOSAL_ONLY","contracts":[...]}. Each entry must copy contract_key and written_identities (identity-only snapshot,file,line,declaration), and provide: verdict, actual_lean_and_blueprint, primary_statement_or_precise_absence, original_locator, domain_hypotheses_constants_endpoints, source_comparison, full_module_and_source_owned_construction_evidence, actual_proof_uses, trust_boundary, findings. Evidence must name mounted source/PDF/text paths, source hashes and exact lines/pages/formulas; shared family evidence may be a separate evidence.json referenced by every entry but per-contract formula/domain comparison remains required. For a finding include exact Lean/Blueprint fragment, exact named primary locator/formula, concrete trigger/proof-bearing use and mathematical impact. Pending work is honest; close as much of the fixed population as possible. Provide concise negative/aligned findings too. Do not emit private reasoning transcripts.

No axioms, sorry, guessed source identities, corpus modifications or scope replacements. At most15 flat payload files, each≤2MiB. LOCK.json={"files":[{"path":"ledger_delta.json","sha256":"actual hash"},...]} lists every other payload; refresh actual hashes. You have2400seconds,64000 generated tokens,400 executor operations,192 responses,4CPUs,64GiB RAM,12GiB scratch. Use /usr/bin/python3.10 and non-login /bin/bash. Generic Mathlib is supplied for definition lookup; full mathematical proof compilation is a separate acceptance stage. Exhaustive source-contract completion, not rhetoric, is the objective.
'''
    prepared=[]
    for i,group in enumerate(groups,1):
        ident=f'audit-{i:02d}'
        directory=DATA/'controller-v1'/ident;packet=DATA/'packets-v1'/ident;packet.mkdir(parents=True)
        (packet/'TASK.md').write_text(task)
        save(packet/'ASSIGNMENT.json',{'group':ident,'classification':'NONEXPERIMENTAL_AUDIT_PROPOSAL_ONLY',
             'contracts':group,'source_roots':{'selected':'/corpus/audit/selected','upstream':'/corpus/audit/upstream'},
             'complete_requested_population_not_heuristic':True})
        pm=directory/'PACKET_MANIFEST.json';save(pm,{'root':str(packet),'files':{x.name:sha(x)for x in sorted(packet.iterdir())}})
        runtime={'schema':'RH_FRONTIER_SOURCE_AUDIT_RUNTIME_V1','condition':'NONEXPERIMENTAL_AUDIT',
                 'task':ident,'replicate':0,'mounts':mounts,'lean_path':base['lean_path'],
                 'external_network':False,'host_tools':False}
        rp=directory/'runtime.json';save(rp,runtime)
        lp=directory/'FIXTURE_LOCK.json';save(lp,{'schema':'RH_FRONTIER_SOURCE_AUDIT_LOCK_V1',
              'reviewed_by':'/root','review_scope':'Parent authorized exact no-auth preparation; inference separately gated by root_review receipt',
              'fixture':True,'condition':'NONEXPERIMENTAL_AUDIT','task':ident,'replicate':0,
              'protocol':pin(HERE/'PROTOCOL.json'),'runtime':pin(rp),'packet_manifest':pin(pm),
              'out':str(directory/'fixture-v1')})
        prepared.append({'trial':ident,'directory':str(directory),'fixture_lock':str(lp),
                  'contracts':len(group),'written_identities':sum(len(x['written_identities'])for x in group),
                  'families':sorted({x['contract_key'][1].split('.')[0]for x in group})})
    save(HERE/'PREPARED_AUDITS_v1.json',{'status':'SIX_EXACT_OFFLINE_AUDITS_PREPARED_NO_INFERENCE',
       'trials':prepared,'protocol_sha256':sha(HERE/'PROTOCOL.json'),'model_calls':0})
    print(json.dumps({'status':'PREPARED_NO_INFERENCE','groups':[(x['trial'],x['contracts'],x['written_identities'])for x in prepared]}))

if __name__=='__main__':main()
