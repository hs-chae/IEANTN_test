#!/usr/bin/env python3
"""Final pre-inference named-source/annotation enrichment; preserve all prior evidence."""
from pathlib import Path
import importlib.util,json,shutil
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('audit_prepare',HERE/'prepare_audits.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
D,DATA=m.D,m.DATA
supp=DATA/'corpus/supplement-v3';m.need(not supp.exists(),'Fresh supplement required')
shutil.copytree(DATA/'corpus/supplement-v2',supp)
(supp/'SUPPLEMENT_CATALOG.json').unlink() # regenerable copied catalog, replaced with exact complete population
shutil.copytree(D/'pnt/named-primary-supplement-v1',supp/'named-arxiv')
journal=supp/'named-journals';journal.mkdir()
prior=D/'pnt/journal-primary-supplement-v1'
for name in ['kadiri_lumley2014_final','platt2017_author','oliveira_esilva2014']:
 for ext in ['.pdf','.txt']:
  path=prior/(name+ext)
  if ext=='.pdf':m.need(path.read_bytes().startswith(b'%PDF-'),'Original PDF magic required')
  shutil.copyfile(path,journal/path.name)
for filename in ['FETCH_RECEIPT.json','EXTRACTION_RECEIPT.json']:
 shutil.copyfile(prior/filename,journal/('historical-'+filename))
route=D/'pnt/journal-original-routes-v2';receipt=json.loads((route/'FETCH_RECEIPT.json').read_text())
accepted=[]
for row in receipt['records']:
 if not row.get('accepted_original_pdf'):continue
 m.need((route/row['path']).read_bytes().startswith(b'%PDF-'),'Original PDF magic required')
 for filename in [row['path'],row['text']]:shutil.copyfile(route/filename,journal/filename)
 accepted.append(row)
m.save(journal/'ORIGINAL_ROUTES_RECEIPT.json',{'records':accepted,'failed_routes_are_not_source_absence':True})
with(supp/'README.md').open('a')as f:f.write('''

Additional exact current-YAML source IDs are frozen in named-arxiv/:
MT1410.3926v1/1401.2689v1, Hiary1507.01261v4, Revers2602.05614v1,
KLN2101.12263v1, Cully2111.10001v5, divisor1911.07369v1,
Platt1203.5712v3 and Helfgott1312.7748v1. Original PDF, official abstract
HTML, source archive and extracted TeX are supplied with exact receipts.
Their first-page titles were inspected and match the named identifiers.
Published Kadiri–Lumley2014 and Oliveira2014, Bristol's author-accepted
Platt2017 manuscript and the Renyi archival Alaoglu–Erdos1944 original are
in named-journals/. The author-accepted version is labeled as such.
AMS route failures and site landing HTML are preserved outside this mounted
source corpus. They do not prove source absence or a mathematical mismatch.
The remaining FKBJ2017, Richstein2001, Trudgian2011 and Diamond1982
original bytes are not supplied; recover their exact published claim from
available named-source material and leave genuinely uncheckable details
pending. Do not confuse those source gaps with the truth of the statements.

Generated registered-node annotations are separately mounted at
/corpus/audit/annotations/{selected,upstream}/docs/nodes. They supplement
full module/YAML attribution. Lack of a generated page does not erase YAML
or module-level attribution. Neither snapshot has traditional Blueprint TeX.
''')
entries=[{'path':'/corpus/audit/supplement/'+p.relative_to(supp).as_posix(),'sha256':m.sha(p),'bytes':p.stat().st_size}for p in sorted(supp.rglob('*'))if p.is_file()]
m.save(supp/'SUPPLEMENT_CATALOG.json',{'classification':'PINNED_ORIGINAL_PRIMARY_SOURCES_NOT_A_COMPLETED_AUDIT','files':entries})
annotations=DATA/'corpus/annotations-v3';annotations.mkdir();annotation_rows=[]
for label,origin in [('selected',m.BASE),('upstream',m.UP)]:
 for p in sorted((origin/'docs/nodes').glob('*.md')):
  rel=p.relative_to(origin);target=annotations/label/rel;target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,target)
  annotation_rows.append({'snapshot':label,'file':rel.as_posix(),'sha256':m.sha(target)})
m.save(annotations/'ANNOTATION_RECEIPT.json',{'scope':'All generated docs/nodes Markdown in both pinned snapshots; not traditional Blueprint TeX','rows':annotation_rows})
trees={'supplement':m.tree(supp,DATA/'controller-v3/trees/supplement.json'),'annotations':m.tree(annotations,DATA/'controller-v3/trees/annotations.json')}
previous=json.loads((HERE/'PREPARED_AUDITS_v2.json').read_text());prepared=[]
for row in previous['trials']:
 ident=row['trial'];directory=DATA/'controller-v3'/ident;old_lock=json.loads(Path(row['fixture_lock']).read_text());runtime=json.loads(Path(old_lock['runtime']['path']).read_text())
 runtime['mounts']=[x for x in runtime['mounts']if x['target']!='/corpus/audit/supplement']+[
   {'role':'literature'if name=='supplement'else'source_annotations','target':'/corpus/audit/'+name,'source':str(path),'manifest':trees[name]}for name,path in [('supplement',supp),('annotations',annotations)]]
 rp=directory/'runtime.json';m.save(rp,runtime)
 prior=json.loads(Path(old_lock['packet_manifest']['path']).read_text());packet=DATA/'packets-v3'/ident;packet.mkdir(parents=True)
 for p in Path(prior['root']).iterdir():shutil.copyfile(p,packet/p.name)
 with(packet/'TASK.md').open('a')as f:f.write('\nThe exact generated node annotations are at /corpus/audit/annotations/{selected,upstream}/docs/nodes; inspect the corresponding page when present in addition to full module and YAML. Supplemental named-paper originals and honest remaining source limitations are listed in /corpus/audit/supplement/README.md.\n')
 pm=directory/'PACKET_MANIFEST.json';m.save(pm,{'root':str(packet),'files':{p.name:m.sha(p)for p in sorted(packet.iterdir())}})
 lp=directory/'FIXTURE_LOCK.json';m.save(lp,{**old_lock,'runtime':m.pin(rp),'packet_manifest':m.pin(pm),'out':str(directory/'fixture-v3')});prepared.append({**row,'directory':str(directory),'fixture_lock':str(lp)})
m.save(HERE/'PREPARED_AUDITS_v3.json',{'status':'FINAL_SIX_SOURCE_AUDITS_PREPARED_NO_INFERENCE','trials':prepared,'protocol_sha256':m.sha(HERE/'PROTOCOL.json'),'model_calls':0,'v1_v2_evidence_preserved':True})
corpus=HERE/'CORPUS_MANIFEST.json';shutil.copyfile(corpus,DATA/'CORPUS_MANIFEST_HISTORICAL_v2.json');d=json.loads(corpus.read_text());d['trees'].update(trees);d['generation']=3;corpus.write_text(json.dumps(d,indent=2)+'\n')
print(json.dumps({'status':'FINAL_PRIMARY_ANNOTATIONS_V3_PREPARED_NO_INFERENCE','supplement_files':len(entries),'annotations':len(annotation_rows),'groups':len(prepared)}))
