import FreshFP.Nu
import FreshFP.Flat

namespace FreshFP

/-- Materialize a patch over arbitrary caller registers and bytes. -/
def realize (im : Image) (p : Patch) (c : Caller) : Caller :=
  {c with x := fun k => (lookup k p.regs).getD (c.x k)
          v := fun k => ((lookup k p.vecs).map (BitVec.ofNat 128)).getD (c.v k)
          mem := postMem im p c}

theorem foldedControls (im : Image) (p : Patch) (c : Caller) :
    (realize im p c).sp = c.sp ∧ (realize im p c).nzcv = c.nzcv ∧
    (realize im p c).fpcr = c.fpcr ∧ (realize im p c).fpsr = c.fpsr :=
  ⟨rfl,rfl,rfl,rfl⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem fftwGprFrame (caller : Caller) (k : Nat) (hk : k ≠ 8) :
    (realize fftw fftwFinal caller).x k = (realize fftw (initial fftw) caller).x k := by
  by_cases h0 : k = 0
  · subst k
    have h : lookup 0 fftwFinal.regs = some outBase := by decide +kernel
    simp [realize,h,initial,start,lookup]
  by_cases hl : k = 30
  · subst k
    have h : lookup 30 fftwFinal.regs = some returnPC := by decide +kernel
    simp [realize,h,initial,start,lookup]
  have hn : lookup k fftwFinal.regs = none := by
    apply lookup_none
    intro p hp he
    rcases fftwRegSpan p hp with x|x|x <;> omega
  simp [realize, hn, initial,start,lookup,h0,hl]

theorem fftwSimdFrame (caller : Caller) (k : Nat) (hk : 2 < k) :
    (realize fftw fftwFinal caller).v k = caller.v k := by
  have hn : lookup k fftwFinal.vecs = none := by
    apply lookup_none
    intro p hp he
    have h := fftwVecSpan p hp
    omega
  simp [realize,hn]

end FreshFP
