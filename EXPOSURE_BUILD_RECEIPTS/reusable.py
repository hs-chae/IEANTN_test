"""Extract generic proof closures from mixed packages without any driver inputs."""
import sys,hashlib,json,re
from pathlib import Path
def h(b):return hashlib.sha256(b).hexdigest()
def run(n,out,log):
 s=n/'Solutions'
 out.mkdir(exist_ok=False)
 hist={}
 def copy(path,dest=None,f=lambda x:x):
  src=(s/path).read_bytes();p=out/(dest or Path(path).name)
  p.parent.mkdir(parents=True,exist_ok=True);b=f(src.decode()).encode()
  if p.exists() or not b:raise ValueError(path)
  p.write_bytes(b);hist[str(p.relative_to(out))]=[path,h(src),h(b)]
 a='RamanujanSourcePV.v1/';c='RHOcticPush.v1/finite-pv/grammar/'
 for x in ['WitnessCGrammar','LCMSourcePV/ASTLoops','LCMSourcePV/ASTRecursorCheck','LCMSourcePV/ASTDeterminism','LCMSourcePV/RestrictedC']:
  copy(a+x+'.lean',x+'.lean')
 def types(v):
  return v[:v.index('import ')]+'import WitnessCGrammar\nnamespace DriverSyntax\nopen LCMSourcePV.Witness.C\n'+v[v.index('inductive ElementType'):v.index('def arrays :')]+v[v.index('def renderArray'):v.index('def actualSource')]+ 'end DriverSyntax\n'
 copy(a+'RamanujanPV/QuotientDriverSource.lean','DriverSyntax.lean',types)
 for x in ['CounterGrammar','CounterRendererSound']:
  copy(c+x+'.lean',f=lambda v:v.replace('RamanujanPV.QuotientDriverSource','DriverSyntax'))
 r='RHExposureStudy.v1/Ramanujan640/source/'
 copy(r+'SharedRH.lean')
 u=r+'RamanujanPV/Intervals.lean'
 src=(s/u).read_text()
 unit=src[src.index('theorem primeCounting_nonneg'):src.index('theorem primeCounting_mono')]
 def power(v):
  return v.replace('import RamAlgebra','import Mathlib\nimport SharedRH\nimport IEANTN.Nodes.Buthe.v1.Conclusions\nimport IEANTN.Vocabulary.PrimeCounting').replace('namespace Ramanujan640','namespace PrimePowerTools').replace('end Ramanujan640','end PrimePowerTools').replace('lemma primeCounting_zero_of_lt_two',unit+'lemma primeCounting_zero_of_lt_two').replace('RamanujanPV.primeCounting_nonneg','primeCounting_nonneg')
 copy(r+'PrimePowerTransport.lean',f=power);hist['PrimePowerTransport.lean'].extend([u,h((s/u).read_bytes())])
 def alias(v):return v.replace('RHContinuation.Ramanujan','RHContinuation.PrimeEstimates').replace('Ramanujan640.','PrimePowerTools.')
 for x in ['LiPVDefinition','ActualLiAbelModel','ActualCompensatedJ','ActualJIdentity','ActualGMPrimitive','ActualGMTransfer','ActualGMClosed']:
  copy('RHContinuation.v1/ramanujan/'+x+'.lean',f=alias)
 copy('RHContinuation.v1/parabolic/FiniteMangoldtAbel.lean',f=alias)
 copy('RHLimit.v1/spectral/SpectralGMRefined.lean',f=alias)
 def arithmetic(v):
  return v.replace('RamanujanPV','ScalarArithmetic').replace('no Ramanujan strict inequality or successful-check premise','no successful-check premise').replace('#print axioms li_two_upper\n','')
 rp=a+'RamanujanPV/'
 for x in ['FiniteScalarMachine','FiniteScalarRules','FiniteScalarEval','FiniteScalarWords','FiniteScalarRows','WideScalar','FiniteCellWords','FiniteLogBounds','FiniteLogCeil','FiniteLogNormalizationBounds','FiniteLogNormalizationUnique','FiniteLogNormalize','FiniteLogSeriesExecute','FiniteLogSeriesInit','FiniteLogSeriesLoop','FiniteLogSeriesReturn','FiniteLogSeriesRules','FiniteLogServices','FiniteLogSource','FiniteLogUpperExecute','FiniteLogUpperPrefix']:
  copy(rp+x+'.lean','ScalarArithmetic/'+x+'.lean',arithmetic)
 def logmath(v):
  section=lambda a,b:v[v.index(a):v.index(b,v.index(a))]
  return arithmetic(v[:v.index('import ')]+'import Mathlib\n'+section('namespace RamanujanPV.AnalyticTransition','/-- Every nonnegative')+section('noncomputable def logAtanhPoly','/- Generic analytic log')+section('/-- Sharp tail required','/-- Exact integer constant')+v[v.index('/-- Mathematics-side correspondence for the exact ceildiv'):])
 copy(rp+'AnalyticTransition.lean','ScalarArithmetic/AnalyticTransition.lean',logmath)
 copy(rp+'FinitePredicateBounds.lean','ScalarArithmetic/FinitePredicateBounds.lean',lambda v:arithmetic(v[:v.index('/-!')]+v[v.index('namespace '):v.index('theorem scaled_square')]+'end RamanujanPV.FinitePredicateBounds\n'))
 copy(a+'c/verified_finite_log.c','c/verified_finite_log.c')
 for x in ['CLogMathLower','CLogSource','CLogNativeRows']:
  copy('RHContinuation.v1/parabolic/'+x+'.lean',f=arithmetic)
 log.write_text(json.dumps(hist,sort_keys=True,indent=2)+'\n')
if __name__=='__main__':run(*map(Path,sys.argv[1:]))
