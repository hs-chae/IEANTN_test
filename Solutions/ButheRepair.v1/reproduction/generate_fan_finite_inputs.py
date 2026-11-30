#!/usr/bin/env python3
"""Deterministically regenerate the fixed Fan numerical proof inputs.

This Python producer is untrusted. Lean must check its output and the C-source
provider before any theorem is accepted. Static proof text is retained as source;
every numerical prime/log/reciprocal/prefix record is recomputed using the pinned
existing theta proposal generator. No new numerical premise is introduced.
"""
import argparse,hashlib,importlib.util,json,os,re
from pathlib import Path

def need(ok,message):
    if not ok:
        raise ValueError(message)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    p=argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument('--repository',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True)
    a=p.parse_args()
    need(not a.out.exists(),'Fresh output directory required')
    base=a.repository/'Solutions/ButheRepair.v1'
    frozen=base/'consumers/generated'
    manifest=json.loads((frozen/'SOURCE_MANIFEST.json').read_text())
    generator=base/'pv/generate_theta_trace.py'
    need(sha(generator)=='1511795fe1b4d02c2443488d6d3a44d16b06293294f1395e343854c6af7313aa','Theta proposal generator changed')
    need(sha(base/'pv/buthe_theta_cells.c')=='bf20fa3190ea3dafcf6ddeb73e2c1cadb0601e007dd71a76dd5809ba3d665dad','Numerical C source changed')
    spec=importlib.util.spec_from_file_location('theta_proposals',generator)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    scale=10**9
    rows=[]
    prefix=0
    for prime in range(2,10001):
        if module.ppbase(prime)!=prime:
            continue
        word=module.loglower(prime)
        need(word>0,'Nonpositive logarithm proposal')
        hi=(scale**2+word-1)//word
        lo=scale**2//(word+896)
        weight=(scale**2+prime*word-1)//(prime*word)
        prefix+=weight
        rows.append((prime,word,hi,lo,weight,prefix))
    need(len(rows)==1229,'Record count differs from locked study')
    selected=[row for row in rows if 241<=row[0]<1000]
    pairs=sum(q[0]<r[0] and r[0]**3<=q[0]**4 for q in selected for r in rows)
    need(len(selected)==116 and pairs==67951,'Locked experimental population changed')
    render=lambda row:'⟨'+','.join(map(str,row))+'⟩'
    a.out.mkdir(parents=True)
    outputs=[]
    for entry in manifest['modules']:
        source=frozen/entry['file']
        need(sha(source)==entry['sha256'],'Frozen proof source changed')
        text=source.read_text()
        name=entry['module']
        if name=='FanFiniteRecords':
            pattern=r'(def records : List PrimeWord := \[\n).*?(\]\n)'
            fresh=',\n'.join('  '+render(row) for row in rows)
            text,count=re.subn(pattern,lambda m:m[1]+fresh+m[2],text,count=1,flags=re.S)
            need(count==1,'Records source template absent')
        elif name.startswith('FanFiniteChunk') and int(name[-3:])>=13:
            index=int(name[-3:])
            fresh=',\n    '.join(render(row) for row in rows[32*index:32*index+32])
            pattern=r'(  change \(\[).*?(\] : List PrimeWord\)\.all rowOK = true)'
            text,count=re.subn(pattern,lambda m:m[1]+fresh+m[2],text,count=1,flags=re.S)
            need(count==1,'Fast chunk source template absent')
        dest=a.out/entry['file']
        dest.write_text(text)
        need(sha(dest)==entry['sha256'],'Regenerated numerical source differs from accepted source')
        outputs.append({'module':name,'file':entry['file'],'sha256':sha(dest)})
    receipt={'status':'REGENERATED_FIXED_PROPOSALS_SOURCE_HASHES_MATCH_NOT_MATHEMATICAL_OR_PV_ACCEPTANCE','generator_sha256':sha(Path(__file__)),'theta_generator_sha256':sha(generator),'C_source_sha256':sha(base/'pv/buthe_theta_cells.c'),'randomness':'none; exact integer arithmetic','parameters':manifest['fixed_parameters'],'outputs':outputs,'python_optimization':__import__('sys').flags.optimize}
    temp=a.out/'REGENERATED.json.tmp'
    temp.write_text(json.dumps(receipt,indent=2)+'\n')
    os.replace(temp,a.out/'REGENERATED.json')
    print('REGENERATED42_FIXED_NUMERICAL_PROOF_SOURCES_NOT_ACCEPTANCE',flush=True)

if __name__=='__main__':
    main()
