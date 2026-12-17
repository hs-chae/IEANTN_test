"""Deterministic proof edit. Run with the original library root and output file."""
import sys,hashlib
from pathlib import Path
src=(Path(sys.argv[1])/'Solutions/DudekPlatt.v3/Bounds.lean').read_bytes()
if hashlib.sha256(src).hexdigest()!='54749164f6afe4b453ab06ce9c01122db75423284d64f1e43eae892d459eaa3f':
 raise ValueError('wrong proof source')
s=src.decode()
up=s[s.index('theorem sq_pi_lt'):s.index('theorem ex_pi_gt_nonneg')]
lo=s[s.index('theorem ex_pi_gt_neg'):s.index('/-- The lower bound, split on the sign')]
up=up.replace('sq_pi_lt','upper (f : ℝ → ℝ) (hf : ∀ x > (0:ℝ), 0 ≤ f x)').replace('(M_a x_a : ℝ)','(M_a x_a : ℝ) (ha : 0 < x_a)').replace('x > x_a','x ≥ x_a')
up=up[:up.index('  have h_nonneg_pi')]+'''  have h_nonneg_pi : 0 ≤ f x := hf x (ha.trans_le hx)
'''+up[up.index('  have h_pos_rhs'):]
lo=lo.replace('ex_pi_gt_neg','lower (f : ℝ → ℝ)').replace('x > xₐ','x ≥ xₐ').replace('x > exp 1 * xₐ','x ≥ exp 1 * xₐ').replace('1 ≤ exp 1 * xₐ','1 < exp 1 * xₐ').replace('/ exp 1 > xₐ','/ exp 1 ≥ xₐ').replace('xₐ * exp 1 < x','xₐ * exp 1 ≤ x').replace('(lt_div_iff₀','(le_div_iff₀').replace('1 * xₐ < x','1 * xₐ ≤ x').replace('log_lt_log (show 0 < exp 1 *','log_le_log (show 0 < exp 1 *')
header=s[:s.index('import Shifts')]+'''-- Adapted from DudekPlatt.v3/Bounds.lean for arbitrary functions and inclusive endpoints.
import Shifts

open Real IEANTN DudekPlatt.v3 DudekPlattSol
namespace Stable

'''
out=header+(up+lo).replace('primeCounting','f').strip()+'\n\nend Stable\n'
Path(sys.argv[2]).write_text(out)
