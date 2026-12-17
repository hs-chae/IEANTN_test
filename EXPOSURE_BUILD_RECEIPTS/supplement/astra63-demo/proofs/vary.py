"""Generalize the LcmDev multiplier in its local gain calculation only."""
from pathlib import Path
import sys,hashlib,re
src=(Path(sys.argv[1])/'Solutions/Lcm.v2/LcmDev.lean').read_bytes()
if hashlib.sha256(src).hexdigest()!='8dc217996e2794218def65ba4269cd8208f8f70740f0bb95b0c0dcca8f5ed14e':raise ValueError('source drift')
s=src.decode()
a=s[s.index('noncomputable def Criterion.M '):s.index('lemma Criterion.m_pos')]
b=s[s.index('lemma Criterion.M_pos'):s.index('theorem Criterion.M_lt')]
c=s[s.index('private lemma σnorm_ratio_ge_aux'):s.index('theorem Criterion.not_highlyAbundant (')]
a=a.replace('Criterion.M (c : Criterion)','Criterion.witness (c : Criterion) (t : ℕ)').replace('c.m *','t *')
body=(b+c).replace('Criterion.m_pos c','ht').replace('c.m_pos','ht').replace('Criterion.M_pos c','c.witness_pos t ht').replace('Criterion.M','Criterion.witness').replace('c.val_p_M_ge_two i','c.val_p_witness_ge_two t ht i').replace("val_two_M_ge_L' c","val_two_witness_ge_L' c t ht").replace('val_two_M_ge','val_two_witness_ge').replace('val_p_M_ge','val_p_witness_ge').replace('σnorm_M_ge','σnorm_witness_ge').replace('c.M','(c.witness t)').replace('c.m','t').replace('(c : Criterion)','(c : Criterion) (t : ℕ) (ht : 0 < t)')
Path(sys.argv[2]).write_text(s[:s.index('import Mathlib')]+'''-- Adaptation of the local-gain lemmas with a freely chosen positive multiplier.
import LcmDev
namespace LcmDev
open ArithmeticFunction hiding log
open Finset Nat Real
'''+a+body.rstrip()+'\nend LcmDev\n')
