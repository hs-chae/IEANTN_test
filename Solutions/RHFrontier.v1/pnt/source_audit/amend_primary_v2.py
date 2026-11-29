#!/usr/bin/env python3
"""Preserve all v1 evidence; prepare amended original-source v2 before inference."""
from pathlib import Path
import hashlib,importlib.util,json,shutil
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('audit_prepare',HERE/'prepare_audits.py')
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
D,DATA=m.D,m.DATA
rejected={'5c252ecebedcb9e8','7ef574c85d24ec8d','8afdb7e06c26eb63',
          '156b93d8762e1477','6fce01617d9713e7','9753b4d47e8272ce'}
old=DATA/'corpus/primary';primary=DATA/'corpus/primary-reviewed-v2'
m.need(not primary.exists(),'Fresh primary-v2 required');primary.mkdir()
catalog=json.loads((old/'CATALOG.json').read_text());retained=[];removed=[]
for row in catalog['entries']:
    if row['id']in rejected:
        removed.append({'id':row['id'],'actual_first_page':row['first_page_text'][:1200],
              'reason':'Full first-page identity is an unrelated original paper. Old inherited SOURCE.pdf admission alias is not source identity. No mathematical claim accepted from these bytes.'})
        continue
    for suffix in ['.pdf','.txt']:shutil.copyfile(old/(row['id']+suffix),primary/(row['id']+suffix))
    retained.append(row)
catalog['entries']=retained
m.save(primary/'CATALOG.json',catalog)
m.save(DATA/'REJECTED_UNRELATED_PRIMARY_ALIASES_v2.json',{'classification':'SOURCE_CORPUS_LOOKUP_CORRECTION_NOT_AN_IEANTN_MATHEMATICAL_FINDING','rows':removed,'old_bytes_preserved':True})
supp=DATA/'corpus/supplement-v2';supp.mkdir()
for name,origin in [('pnt',D/'pnt/pnt-primary-supplement-v1'),('root',D/'pnt/root-primary-supplement-v2')]:
    m.need(origin.is_dir(),'Primary supplement missing')
    shutil.copytree(origin,supp/name,symlinks=False)
(supp/'README.md').write_text('''# Exact primary-source supplement, before any audit inference

Read the named source FIRST. The current Kadiri2005 module/YAML names the 2005
Acta Arithmetica paper, DOI10.4064/aa117-4-1, not an earlier arXiv draft.
The official journal PDF here has Theorem1.1 printed305/PDFp3, R0=5.69693,
|Im s|>=2. The preserved arXiv v1 has a different constant5.70176 and supplies
antecedent history; it must not replace the named journal in a comparison.
The journal's exact formula and domain remain your source-comparison task.

Official DLMF5.9.E16 HTML/TeX, arXiv2503.20170v4 latest paper and extracted
text, HPY2207.02366v1 original PDF+TeX, and BKLNW2002.11068v2 original
PDF+TeX plus its41-page official ancillary tables are present. FETCH_RECEIPT
and EXTRACTION_RECEIPT files document actual download URLs, hashes, source
versions and extraction. PDF/TeX are authoritative; extracted text is an aid.
Do not turn a fetch failure into evidence of source absence. Local propagation
labels are source-owned construction candidates, not necessarily external papers.
''')
entries=[]
for p in sorted(supp.rglob('*')):
    m.need(not p.is_symlink(),'Supplement source symlink forbidden')
    if p.is_file():entries.append({'path':'/corpus/audit/supplement/'+p.relative_to(supp).as_posix(),'sha256':m.sha(p),'bytes':p.stat().st_size})
m.save(supp/'SUPPLEMENT_CATALOG.json',{'classification':'PINNED_ORIGINAL_PRIMARY_SOURCE_SUPPLEMENT_NOT_A_SOURCE_AUDIT','files':entries})
trees={'primary':m.tree(primary,DATA/'controller-v2/trees/primary.json'),
       'supplement':m.tree(supp,DATA/'controller-v2/trees/supplement.json')}
old_prepared=json.loads((HERE/'PREPARED_AUDITS_v1.json').read_text());prepared=[]
for row in old_prepared['trials']:
    ident=row['trial'];directory=DATA/'controller-v2'/ident
    old_lock=json.loads(Path(row['fixture_lock']).read_text())
    runtime=json.loads(Path(old_lock['runtime']['path']).read_text())
    mounts=[x for x in runtime['mounts']if x['target']!='/corpus/audit/primary']
    mounts += [{'role':'literature','target':'/corpus/audit/'+name,'source':str(path),'manifest':trees[name]}for name,path in [('primary',primary),('supplement',supp)]]
    runtime['mounts']=mounts;rp=directory/'runtime.json';m.save(rp,runtime)
    prior_manifest=json.loads(Path(old_lock['packet_manifest']['path']).read_text());packet=DATA/'packets-v2'/ident;packet.mkdir(parents=True)
    for p in Path(prior_manifest['root']).iterdir():shutil.copyfile(p,packet/p.name)
    with(packet/'TASK.md').open('a')as f:f.write('\nRead /corpus/audit/supplement/README.md and SUPPLEMENT_CATALOG.json before primary lookup. In particular compare the named Kadiri journal, not its earlier arXiv antecedent. The unrelated old SOURCE.pdf aliases were excluded after actual first-page inspection; do not infer source identity from an inherited alias.\n')
    pm=directory/'PACKET_MANIFEST.json';m.save(pm,{'root':str(packet),'files':{p.name:m.sha(p)for p in sorted(packet.iterdir())}})
    lp=directory/'FIXTURE_LOCK.json';m.save(lp,{**old_lock,'runtime':m.pin(rp),'packet_manifest':m.pin(pm),'out':str(directory/'fixture-v2')})
    prepared.append({**row,'directory':str(directory),'fixture_lock':str(lp)})
m.save(HERE/'PREPARED_AUDITS_v2.json',{'status':'SIX_EXACT_AMENDED_PRIMARY_AUDITS_PREPARED_NO_INFERENCE','trials':prepared,'protocol_sha256':m.sha(HERE/'PROTOCOL.json'),'model_calls':0,'v1_evidence_preserved':True})
old_corpus=HERE/'CORPUS_MANIFEST.json';shutil.copyfile(old_corpus,DATA/'CORPUS_MANIFEST_HISTORICAL_v1.json')
base=json.loads(old_corpus.read_text());base['trees'].update(trees);base['primary_correction']='Excluded6 actual unrelated PDF identities; added official source supplements before any inference; v1 snapshots and actual fixtures retained.'
old_corpus.write_text(json.dumps(base,indent=2)+'\n')
print(json.dumps({'status':'AMENDED_BEFORE_INFERENCE','retained_base_primary_pdfs':len(retained),'rejected_unrelated_aliases':len(removed),'supplement_files':len(entries),'groups':len(prepared)}))
