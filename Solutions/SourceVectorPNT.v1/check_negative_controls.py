"""Exercise actual input-rejection CLI in normal/-O/-OO without editing source.
Owned hardlink fixture is previewed, checked and removed only after all rejections.
"""
from pathlib import Path
import argparse,hashlib,json,os,shutil,subprocess,sys
P=Path(__file__).resolve().parent
def need(v,m):
 if not v:raise ValueError(m)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path,required=True);a=ap.parse_args();out=a.out.resolve();need(not out.exists()and not out.is_relative_to(P),'fresh external ownedoutput');out.mkdir(parents=True);fixture=out/'wrong-source-package';shutil.copytree(P,fixture,copy_function=os.link)
 lock=json.loads((P/'SOURCE_PACKAGE_LOCK.json').read_text());expected=sorted([x['path']for x in lock['files']]+['SOURCE_PACKAGE_LOCK.json']);actual=sorted(str(p.relative_to(fixture))for p in fixture.rglob('*')if p.is_file());need(actual==expected and not any(p.is_symlink()for p in fixture.rglob('*')),'exactownedfixturepreview')
 target=fixture/'Solution.lean';original=target.read_bytes();target.unlink();target.write_bytes(original+b'\n');wrong=sha(target);need(sha(P/'Solution.lean')!=wrong,'onlyownedcopychanged')
 preview=dict(fixture=str(fixture),expected_paths=expected,source_package_lock_sha256=sha(P/'SOURCE_PACKAGE_LOCK.json'),wrong_solution_sha256=wrong,qualification='Onlyfreshownedfixturefileswillbeunlinked; originalsourcesandhardlinkedacceptedobjectsnevermodified. No proof/cacheobjects included.');(out/'CLEANUP_PREVIEW.json').write_text(json.dumps(preview,indent=2)+'\n');records=[]
 for name,flags in [('NORMAL',[]),('O',['-O']),('OO',['-OO'])]:
  dest=out/('rejected-'+name);cmd=[sys.executable,*flags,'-I','-B',str(fixture/'reproduce.py'),'--check-inputs-only','--out',str(dest)];q=subprocess.run(cmd,capture_output=True,text=True);(out/(name+'.stdout')).write_text(q.stdout);(out/(name+'.stderr')).write_text(q.stderr)
  need(q.returncode!=0 and not(dest/'RECEIPT.json').exists()and 'Locked exact package source Solution.lean'in q.stderr,'actualfailclosed '+name);records.append(dict(mode=name,command=cmd,exit_code=q.returncode,stdout_sha256=sha(out/(name+'.stdout')),stderr_sha256=sha(out/(name+'.stderr'))))
 need(sorted(str(p.relative_to(fixture))for p in fixture.rglob('*')if p.is_file())==expected,'unchangedexactfixturepopulation')
 for row in lock['files']:need(sha(P/row['path'])==row['sha256'],'realpackagepreserved '+row['path'])
 need(fixture.is_relative_to(out)and fixture.name=='wrong-source-package'and not fixture.is_symlink(),'verifiedownedcleanuproot')
 for path in fixture.rglob('*'):need(not path.is_symlink()and path.resolve().is_relative_to(fixture),'cleanupcannotescape')
 (out/'WRONG_SOLUTION.lean.txt').write_bytes(target.read_bytes());shutil.rmtree(fixture);need(not fixture.exists(),'ownedfixturecleaned')
 (out/'RECEIPT.json').write_text(json.dumps(dict(status='PASS_ACTUAL_PACKAGE_CLI_WRONG_SOURCE_REJECTION_NORMAL_O_OO',records=records,original_source_lock_sha256=sha(P/'SOURCE_PACKAGE_LOCK.json'),original_package_preserved=True,owned_fixture_safely_cleaned=True,fixture_files=len(expected),accepted_proof_objects_deleted=False,qualification='ActualCLIsrejecthashchangedsourceinalloptimizationmodesbeforeproofcompilation; nofailureisretrospectivelycountedasmathsuccess.'),indent=2)+'\n');print('PASS_ACTUAL_PACKAGE_CLI_WRONG_SOURCE_REJECTION_NORMAL_O_OO')
if __name__=='__main__':main()
