#!/usr/bin/python3
"""Identify ONLY the pinned generic toolchain/dependencies for a clean rebuild.
No IEANTN/application object directory is added to LEAN_PATH.
"""
import argparse,hashlib,json,os,subprocess
from pathlib import Path
PINS=[('mathlib','71a80585ee495fc24472fd0eaffc89d94e4fd8d6'),
 ('plausible','d9598f07b1bc701f1e3aae163d2681c1fd978793'),
 ('LeanSearchClient','ba67e212be1197b84c1f1f6299488a10a3002713'),
 ('importGraph','1681d78dd6e65e38b143f9740d829c826673807c'),
 ('proofwidgets','a8acbfd87375ff4abe14ce09db5b7664d383bc7f'),
 ('aesop','18889deb9e83ea7420ef51c160d6f88552e744e3'),
 ('Qq','507746ab8f4b643ccdacb2ec4cdb5853fa9f8ab3'),
 ('batteries','4cac2177c37f5530c4da76aa8e4307f3fc9e4dcb')]
def need(value,message):
    if not value:raise ValueError(message)
def main():
    p=argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument('--lean',type=Path,required=True);p.add_argument('--mathlib',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True);a=p.parse_args()
    lean=a.lean.resolve(strict=True);mathlib=a.mathlib.resolve(strict=True)
    version=subprocess.check_output([str(lean),'--version'],text=True).strip()
    need('version 4.34.0-rc2,'in version and 'commit 6a10ac8c22beadecabdbb0919c2b50214762f91d'in version,'Wrong pinned Lean version/commit')
    paths=[]
    for name,commit in PINS:
        root=mathlib if name=='mathlib'else mathlib/'.lake/packages'/name
        actual=subprocess.check_output(['git','-C',str(root),'rev-parse','HEAD'],text=True).strip()
        need(actual==commit,'Wrong pinned generic dependency '+name)
        objects=root/'.lake/build/lib/lean';need(objects.is_dir(),'Generic objects not built/fetched '+name)
        paths.append(str(objects))
    need(not a.out.exists(),'Fresh generic context output required')
    context={'compiler':str(lean),'compiler_sha256':hashlib.sha256(lean.read_bytes()).hexdigest(),
      'compiler_version':version,'generic_lean_path':':'.join(paths),
      'generic_dependencies':[{'name':n,'revision':r}for n,r in PINS],
      'status':'PINNED_GENERIC_ARGUMENTS_ONLY_NOT_MATHEMATICAL_PROOF'}
    tmp=a.out.with_name('.'+a.out.name+'.pending-'+str(os.getpid()));tmp.write_text(json.dumps(context,indent=2)+'\n');os.link(tmp,a.out);tmp.unlink()
    print('PINNED_GENERIC_ONLY_CONTEXT_READY')
if __name__=='__main__':main()
