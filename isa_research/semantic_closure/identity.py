"""Reopen the six workload images, official archive and all three original Git trees."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path.insert(0,str(HERE.parent/'interface'))
from freeze import make as primecover


def sha(path):
    with path.open('rb') as fd:
        return hashlib.file_digest(fd,'sha256').hexdigest()


def check(spec):
    pins=spec['original_revisions']
    inputs={'dm':('arm64_semantics','ISA_DM_ROOT','/tmp/lcm-isa-upstream-1212'),
            'sb':('s2n_bignum','ISA_SB_ROOT','/tmp/isa-hol-s2n-source'),
            'hol':('hol_light','ISA_HOL_ROOT','/tmp/isa-hol-light')}
    receipt={'original_trees':{},'workload_files':{}}
    for name,(key,env,default) in inputs.items():
        checkout=Path(os.environ.get(env,default))
        head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=checkout,text=True).strip()
        if head!=pins[key]:
            raise ValueError(f'wrong original {name}: {head}')
        subprocess.run(['git','diff','--quiet',head,'--'],cwd=checkout,check=True)
        tree=subprocess.check_output(['git','rev-parse','HEAD^{tree}'],cwd=checkout,text=True).strip()
        receipt['original_trees'][name]={'revision':head,'tree':tree}
    archive=Path(os.environ.get('ARM_XML_ARCHIVE','/tmp/A64_ISA_xml_v86A-2019-12.tar.gz'))
    receipt['archive_sha256']=sha(archive)
    if receipt['archive_sha256']!=spec['authority']['sha256']:
        raise ValueError('wrong Arm release archive')
    image=ROOT/'binary_lcm/image'
    primary=primecover(image/'primecover.elf',image/'MANIFEST.json')['artifact']
    if primary!=spec['integer_artifact']:
        raise ValueError('wrong PrimeCover loadable image, source or layout')
    receipt['workload_files']['primecover.elf']=primary['elf_sha256']
    for name,digest in spec['artifacts'].items():
        actual=sha(HERE.parent/'fp/inputs'/name)
        if actual!=digest:
            raise ValueError('modified ELF: '+name)
        receipt['workload_files'][name]=actual
    return receipt


if __name__=='__main__':
    print(json.dumps(check(json.loads((HERE/'SCOPE.json').read_text())),indent=2,sort_keys=True))
