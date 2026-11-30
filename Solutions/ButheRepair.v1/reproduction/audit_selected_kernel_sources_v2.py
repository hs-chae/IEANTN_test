#!/usr/bin/python3
"""Scoped Lean proof-validity source audit, not a general repository scan.
Comments/strings are masked before executable proof-admission candidates are found.
Metaprogramming must receive a source-hash-specific independent review entry.
"""
import argparse,hashlib,json,os,re
from pathlib import Path

def need(value,message):
    if not value:raise ValueError(message)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p):
    def pairs(rows):
        result={}
        for k,v in rows:
            need(k not in result,'Duplicate JSON key');result[k]=v
        return result
    return json.loads(p.read_bytes(),object_pairs_hook=pairs,parse_constant=lambda _:(_ for _ in ()).throw(ValueError('Nonfinite JSON')))
def code_only(text):
    chars=list(text);i=0;depth=0;string=False
    while i<len(chars):
        if depth:
            if text.startswith('/-',i):chars[i:i+2]='  ';depth+=1;i+=2
            elif text.startswith('-/',i):chars[i:i+2]='  ';depth-=1;i+=2
            else:
                if chars[i]!='\n':chars[i]=' '
                i+=1
        elif string:
            if text[i]=='\\':
                chars[i]=' ';i+=1
                if i<len(chars):
                    if chars[i]!='\n':chars[i]=' '
                    i+=1
            elif text[i]=='"':chars[i]=' ';string=False;i+=1
            else:
                if chars[i]!='\n':chars[i]=' '
                i+=1
        elif text.startswith('/-',i):chars[i:i+2]='  ';depth=1;i+=2
        elif text.startswith('--',i):
            while i<len(chars)and chars[i]!='\n':chars[i]=' ';i+=1
        elif text[i]=="'":
            literal=re.match(r"'(?:\\.|[^\\'\n])'",text[i:])
            if literal:
                length=len(literal[0]);chars[i:i+length]=' '*length;i+=length
            else:i+=1
        elif text[i]=='"':chars[i]=' ';string=True;i+=1
        else:i+=1
    need(depth==0 and not string,'Unterminated Lean comment/string in selected source')
    return ''.join(chars)
def main():
    p=argparse.ArgumentParser(allow_abbrev=False);p.add_argument('--repository',type=Path,required=True)
    p.add_argument('--manifest',type=Path,required=True);p.add_argument('--reviewed-meta',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True);a=p.parse_args();repo=a.repository.resolve(strict=True)
    manifest=load(a.manifest);reviews=load(a.reviewed_meta);rows=[];pending=[];admissions=[];placeholders=[]
    fixtures=set(manifest.get('runtime_type_roots',[]))
    need(not fixtures.intersection(manifest['roots']),'A statement fixture was marked as a proof root')
    for item in manifest['sources']:
        need((item.get('role','proof-application')=='statement-type-fixture')==(item['module']in fixtures),'Inconsistent type fixture role')
        if item['module']not in fixtures:need(not fixtures.intersection(d['module']for d in item['imports']),'Proof source imports an admitted type fixture')
    for item in manifest['sources']:
        source=repo/item['file'];need(sha(source)==item['sha256'],'Selected source changed')
        raw=source.read_text();code=code_only(raw);meta=[];references=[]
        for line,text in enumerate(code.splitlines(),1):
            if re.search(r'\bdebug\.skipKernelTC\b',text):admissions.append({'module':item['module'],'line':line,'kind':'kernel-option-manipulation','code':raw.splitlines()[line-1]})
            if re.search(r'\b(?:axiom|sorry|admit)\b',text):
                if item['module']in fixtures and re.fullmatch(r'\s*sorry\s*',text):placeholders.append({'module':item['module'],'line':line,'role':'isolated-statement-type-placeholder-NOT-a-mathematical-proof'})
                else:admissions.append({'module':item['module'],'line':line,'kind':'proof-admission-candidate','code':raw.splitlines()[line-1]})
            if re.search(r'\b(?:mkConst|mkApp|const)\b.*\b(?:sorryAx|ofReduceBool|trustCompiler)\b',text):admissions.append({'module':item['module'],'line':line,'kind':'constructed-unverified-proof-leaf','code':raw.splitlines()[line-1]})
            if re.search(r'\b(?:unsafe|elab|elab_rules|run_cmd|macro|macro_rules|initialize|setEnv|modifyEnv|addDecl|addAndCompile|evalExpr)\b',text):meta.append({'line':line,'code':raw.splitlines()[line-1]})
            if re.search(r'\b(?:sorryAx|ofReduceBool|trustCompiler)\b',text):references.append({'line':line,'code':raw.splitlines()[line-1]})
        review=reviews.get(item['module'])
        if meta:
            if review is None or review['sha256']!=item['sha256']:pending.append(item['module'])
            else:need(bool(review['review']),'Missing metaprogram review explanation')
        rows.append({'module':item['module'],'file':item['file'],'sha256':item['sha256'],
          'meta_candidates':meta,'proof_name_references':references,'review':review,
          'role':item.get('role','proof-application'),'isolated_statement_placeholders':sum(r['module']==item['module']for r in placeholders),
          'active_kernel_option_or_admission_candidate':any(r['module']==item['module']for r in admissions)})
    need(not a.out.exists(),'Fresh source-trust receipt required');a.out.parent.mkdir(parents=True,exist_ok=True)
    result={'status':'PASS_SCOPED_KERNEL_PROOF_VALIDITY_SOURCE_REVIEW'if not pending and not admissions else'PENDING_SOURCE_REVIEW_NOT_ACCEPTANCE',
      'scope_roots':manifest['roots'],'selected_application_modules':len(rows),'manifest_sha256':sha(a.manifest),
      'rows':rows,'active_admission_candidates':admissions,'pending_meta_modules':pending,
      'isolated_statement_type_placeholders':placeholders,'statement_type_fixture_modules':sorted(fixtures),
      'mathematical_proof_root_inventory_excludes_type_fixtures':True,
      'reviewed_meta_sha256':sha(a.reviewed_meta),'scanner_sha256':sha(Path(__file__)),
      'boundary':'Exact source review plus separate actual default-kernel negative controls; generic pinned Lean/Mathlib remains the documented infrastructure trust boundary.'}
    tmp=a.out.with_name('.'+a.out.name+'.pending-'+str(os.getpid()));tmp.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n');os.link(tmp,a.out);tmp.unlink()
    need(not admissions and not pending,'Exact selected source review remains pending')
    print(result['status'],len(rows),'modules')
if __name__=='__main__':main()
