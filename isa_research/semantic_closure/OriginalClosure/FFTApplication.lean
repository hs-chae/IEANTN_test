import OriginalClosure.FFTMask
import SemanticFP.FFTError

namespace OriginalClosure.FFTApplication
open Arm64 FreshFP FreshFP.FFTCore SemanticFP FFTWPoly ZeroFreeFFT
open OriginalClosure.FFTMask

def imageWord (pc : UInt64) : Option (BitVec 32) := do
  let i := (pc - vectorLayout.im.textBase).toNat
  let bytes := vectorLayout.im.text
  let a ← bytes[i]?
  let b ← bytes[i+1]?
  let c ← bytes[i+2]?
  let d ← bytes[i+3]?
  return d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec

theorem text_at_guard : imageWord site = some raw := by decide +kernel

/-- Only the native input coordinates read by this instruction are needed. All
    other original fields can be chosen independently by the caller. -/
def nativeInput (seed : CpuState Unit Unit) (s : S) : CpuState Unit Unit :=
  {seed with pc := s.pc.toBitVec, regs := ⟨fun i => (xr s i.toNat).toBitVec⟩}

def restore (s : S) (t : CpuState Unit Unit) : S :=
  xw {s with pc := UInt64.ofBitVec t.pc} 8 (UInt64.ofBitVec (t.readReg .W64 (.gpr 8)))

def mixedStep (seed : CpuState Unit Unit) (s : S) : Option S := do
  if s.pc = site then
    let w ← imageWord s.pc
    let i ← Arm64.decode w
    return restore s (execInstPure i (nativeInput seed s))
  else
    FFT.step vectorLayout sourceTable s

theorem mixed_agrees (seed : CpuState Unit Unit) (s : S) :
    mixedStep seed s = FFT.step vectorLayout sourceTable s := by
  by_cases pc : s.pc = site
  · have aligned : s.pc.toNat % 4 = 0 := by rw [pc]; decide
    have fetched := table_fetched
    rw [own_decode,←pc] at fetched
    have old : FFT.step vectorLayout sourceTable s = tick sourceTable s := by
      simp [FFT.step,FFT.current,aligned,fetched,tick]
    rw [old,own_step s pc]
    unfold mixedStep
    rw [ite_eq_left pc]
    have fetchedWord : imageWord s.pc = some raw := pc ▸ text_at_guard
    rw [fetchedWord]
    change ((Arm64.decode raw).map (fun i => execInstPure i (nativeInput seed s))).map (restore s) = _
    rw [native_action]
    rfl
  · simp [mixedStep,pc]

theorem paths (seed : CpuState Unit Unit) {n : Nat} {a b : S} :
    Path (mixedStep seed) (FFT.valid vectorLayout sourceTable) n a b ↔
      Path (FFT.step vectorLayout sourceTable) (FFT.valid vectorLayout sourceTable) n a b := by
  have same := funext (mixed_agrees seed)
  rw [same]

theorem endpoint (seed : CpuState Unit Unit) :
    ∃ t, Path (mixedStep seed) (FFT.valid vectorLayout sourceTable) 4959 concreteEntry t ∧
      t.pc = 0x210c1c ∧ t.fpsr = 16 ∧ FFTError.Enclosed (coeff t) ∧ PolynomialCertificate 16 canonicalReal := by
  obtain ⟨t,p,done,flags,h⟩ := FFT.vectorBody
  have mixed := (paths seed).mpr p
  have read := FFTError.vectorResult ((paths seed).mp mixed)
  exact ⟨t,mixed,done,flags,read⟩

/-- Every terminal state of the revised execution supplies its own words and
    polynomial enclosure, including the admitted FP status. -/
theorem readback (seed : CpuState Unit Unit) {t : S}
    (p : Path (mixedStep seed) (FFT.valid vectorLayout sourceTable) 4959 concreteEntry t) :
    FFTError.Enclosed (coeff t) ∧ PolynomialCertificate 16 canonicalReal :=
  FFTError.vectorResult ((paths seed).mp p)

end OriginalClosure.FFTApplication
