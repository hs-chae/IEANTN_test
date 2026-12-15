"""Fixed768-cell actual source suffix family, all inputs/algorithms unchanged."""
from pathlib import Path
import hashlib,json
B=Path(__file__).resolve().parent;R=B.parents[1]
def need(v,m):
 if not v:raise ValueError(m)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 out=B/'family-source/SourceVectorBudgetsV1';need(not out.exists(),'fresh source family');out.mkdir(parents=True);records=[]
 for b in range(96):
  mod=f'SourceVectorBudgetsV1.Block{b:02d}';t='''/- Exact actual C U300 suffix executions. Both initialized low fields remain
arbitrary; numerical guard/word results are proved by the actual source evaluator. -/
import SynergyVectorC300.FamilyAPI
import Lean.Util.CollectAxioms
import Mathlib.Tactic.IntervalCases
open Lean Meta Elab Tactic
namespace NAMESPACE
open ScopedC ScopedC.Machine ScopedNumerical SynergyVectorC300
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
'''.replace('NAMESPACE',mod);roots=[]
  for j in range(8):
   name=f'execution{j}';t+=f'''theorem {name} : FamilyAPI.ExactRow {8*b+j} := by
 intro cLo dLo
 unfold Budget.run
 run_tac do
  let goal←getMainGoal
  let target←goal.getType
  let args:=target.getAppArgs
  unless target.getAppFn.isConstOf ``Eq && args.size==3 do
   throwError "expected exact U300 source suffix equality"
  goal.assign (←mkEqRefl args[1]!)
#print axioms {name}
''';roots.append(mod+'.'+name)
  t+=f'''theorem rows (i : Nat) (lower : {8*b} ≤ i) (upper : i < {8*b+8}) :
 FamilyAPI.ExactRow i := by
 interval_cases i
'''+''.join(f' · exact execution{j}\n'for j in range(8))+'#print axioms rows\nend\nend '+mod+'\n';roots.append(mod+'.rows');p=out/f'Block{b:02d}.lean';p.write_text(t);records.append(dict(block=b,module=mod,path=str(p.relative_to(R)),source_sha256=sha(p),roots=roots))
 t=''.join(f'import SourceVectorBudgetsV1.Block{b:02d}\n'for b in range(96))+'''namespace SourceVectorBudgetsV1.All
open SynergyVectorC300
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem rows (i : Nat) (inside : i < 768) : FamilyAPI.ExactRow i := by
 let b:=i/8
 have bound : b < 96 := by dsimp [b];omega
 have lower : 8*b ≤ i := by dsimp [b];omega
 have upper : i < 8*b+8 := by dsimp [b];omega
 interval_cases b
'''+''.join(f' · exact Block{b:02d}.rows i (by omega) (by omega)\n'for b in range(96))+'#print axioms rows\nend SourceVectorBudgetsV1.All\n';p=out/'All.lean';p.write_text(t)
 plan=dict(status='FIXED_SOURCE_SUFFIX_FAMILY_PREPARED_NOT_ACCEPTED',blocks=records,aggregate=dict(module='SourceVectorBudgetsV1.All',path=str(p.relative_to(R)),source_sha256=sha(p),roots=['SourceVectorBudgetsV1.All.rows']),cells=768,block_size=8,proof_roots=865,proposals_source='research/direct-vector300-v1/lean/SynergyVector300/Data.lean',proposals_source_sha256=sha(R/'research/direct-vector300-v1/lean/SynergyVector300/Data.lean'),qualification='Kernel computations verify actual source evaluator outcomes, not a hardcoded output primitive. Whole source point/loop/I/O/read+ANT composition remains separate.')
 (B/'FAMILY_PLAN_V1.json').write_text(json.dumps(plan,indent=2)+'\n');print('prepared96blocks/768actualsuffixes +aggregate')
if __name__=='__main__':main()
