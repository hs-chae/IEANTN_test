import OriginalClosure.FFTTerminal
import Branches

namespace OriginalClosure.FFTApplication
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
open Arm64 FreshFP FreshFP.FFTCore SemanticFP FFTWPoly ZeroFreeFFT
open OriginalClosure.FFTMask

def textByte (a : BitVec 64) : Option UInt8 :=
  vectorLayout.im.text[(UInt64.ofBitVec a-vectorLayout.im.textBase).toNat]?

/-- Install only the immutable text. Every other original memory cell, including
    its permission and metadata, is inherited from the caller's seed. -/
def textMemory (m : Mem Unit) : Mem Unit :=
  ⟨fun a => match textByte a with
    | some b => some (some (Perm.rx,()),b.toBitVec)
    | none => m.cells a⟩

def runningInput (seed : CpuState Unit Unit) (s : S) : CpuState Unit Unit :=
  { nativeInput seed s with status := .Running, mem := textMemory seed.mem }

private theorem machineBytes :
    textByte (site.toBitVec+0#64) = some 0x08 ∧ textByte (site.toBitVec+1#64) = some 0xf9 ∧
    textByte (site.toBitVec+2#64) = some 0x40 ∧ textByte (site.toBitVec+3#64) = some 0x92 := by decide +kernel

private theorem fetch_word (p : CpuProgram Unit Unit) (m : Mem Unit) (a : BitVec 64) (w : BitVec 32)
    (aligned : a.toNat%4=0) (allowed : m.canExec a 4=true) (bytes : m.read32 a=w) :
    p.fetchMem m a = Arm64.decode w := by simp [CpuProgram.fetchMem,aligned,allowed,bytes]

theorem fetchedGuard (p : CpuProgram Unit Unit) (seed : CpuState Unit Unit) (s : S) (pc : s.pc=site) :
    p.fetchMem (runningInput seed s).mem (runningInput seed s).pc =
      some (.logicalImm .W64 .AND (.gpr 8) (.gpr 8) mask) := by
  obtain ⟨a,b,c,d⟩ := machineBytes
  have b0 : textByte site.toBitVec = some 8 := a
  have w : (textMemory seed.mem).read32 site.toBitVec = raw := by
    simp only [Mem.read32,Mem.read8,textMemory,a,b,c,d]
    rfl
  have x : (textMemory seed.mem).canExec site.toBitVec 4 = true := by
    have grant (q : BitVec 64) (v : UInt8) (h : textByte q = some v) :
        (textMemory seed.mem).perm q = some Perm.rx := by simp [Mem.perm,textMemory,h]
    have at1 := grant _ _ b
    have at2 : (textMemory seed.mem).perm ((site.toBitVec+1#64)+1#64) = some Perm.rx := grant _ _ c
    have at3 : (textMemory seed.mem).perm (((site.toBitVec+1#64)+1#64)+1#64) = some Perm.rx := grant _ _ d
    simp only [Mem.canExec,Mem.allPerm,grant _ _ b0,at1,at2,at3]
    rfl
  change p.fetchMem (textMemory seed.mem) s.pc.toBitVec = _
  rw [pc]
  exact (fetch_word p _ _ raw (by decide) x w).trans native_decode

def fetchedStep (p : CpuProgram Unit Unit) (seed : CpuState Unit Unit) (s : S) : Option S := do
  if s.pc = site then
    let d := runningInput seed s
    let i ← p.fetchMem d.mem d.pc
    return restore s (execInstPure i d)
  else FFT.step vectorLayout sourceTable s

theorem fetched_agrees (p : CpuProgram Unit Unit) (seed : CpuState Unit Unit) (s : S) :
    fetchedStep p seed s = mixedStep seed s := by
  by_cases pc : s.pc=site
  · simp only [fetchedStep,mixedStep,pc,ite_true,text_at_guard,
      fetchedGuard p seed s pc]
    rfl
  · simp [fetchedStep,mixedStep,pc]

/-- On the fixed path and at every other visit with the same physical PC, the
    complete original successor set is a singleton and supplies the restored
    registers. This holds for every original syscall relation. -/
theorem original_guard_step (p : CpuProgram Unit Unit) (seed : CpuState Unit Unit) (s : S) (pc : s.pc=site) :
    ∃! u : CpuState Unit Unit, Step p (runningInput seed s) u ∧
      fetchedStep p seed s = some (restore s u) := by
  let d := runningInput seed s
  let i := Instr.logicalImm .W64 .AND (.gpr 8) (.gpr 8) mask
  have found : p.fetchMem d.mem d.pc = some i := fetchedGuard p seed s pc
  have law (t : CpuState Unit Unit) := HOLBridge.DeepMind.step_of_fetch p d t i rfl found (by decide)
  refine ⟨execInstPure i d,⟨(law _).mpr rfl,?_⟩,fun u h => (law _).mp h.1⟩
  unfold fetchedStep
  rw [ite_eq_left pc]
  change (p.fetchMem d.mem d.pc).bind _ = _
  rw [found]
  rfl

theorem fetched_readback (p : CpuProgram Unit Unit) (seed : CpuState Unit Unit) {t : S}
    (path : Path (fetchedStep p seed) (FFT.valid vectorLayout sourceTable) 4959 concreteEntry t) :
    FFTError.Enclosed (coeff t) ∧ PolynomialCertificate 16 canonicalReal := by
  have same := funext (fetched_agrees p seed)
  exact readback seed (same ▸ path)

theorem executable_guard_and_result (p : CpuProgram Unit Unit) (seed : CpuState Unit Unit) :
    Path (fetchedStep p seed) (FFT.valid vectorLayout sourceTable) 4955 concreteEntry guardEntry ∧
    (∃! u : CpuState Unit Unit, Step p (runningInput seed guardEntry) u ∧
      fetchedStep p seed guardEntry = some (restore guardEntry u)) ∧
    Path (fetchedStep p seed) (FFT.valid vectorLayout sourceTable) 4960 concreteEntry
      {finalFFT with pc := 0x210c28} ∧
    FFTError.Enclosed (coeff {finalFFT with pc := 0x210c28}) ∧ PolynomialCertificate 16 canonicalReal := by
  obtain ⟨pre,final,_,_⟩ := checked_guard_and_result seed
  have eq := funext (fetched_agrees p seed)
  have before := (paths seed).mpr (FFT.path_of_trace strictFFTBody)
  obtain ⟨enc,poly⟩ := fetched_readback p seed (eq ▸ before)
  exact ⟨eq ▸ pre,original_guard_step p seed guardEntry at_guard.1,eq ▸ final,enc,poly⟩

end OriginalClosure.FFTApplication
