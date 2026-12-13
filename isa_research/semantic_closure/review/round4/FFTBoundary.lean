import OriginalClosure.FFTFetched

namespace RoundFour.FFT
set_option maxRecDepth 131072
set_option maxHeartbeats 0
open Arm64 FreshFP FreshFP.FFTCore OriginalClosure.FFTApplication OriginalClosure.FFTMask

private def cmpState := (trace fftOps 13 c17_206).getD c17_206
private def storedState := (trace fftOps 14 c17_206).getD c17_206

private def noStack : CpuState Unit Unit := {os := ()}
private def store := Instr.stpSimd .Q128 2 3 (.Offset .sp 80)

private theorem original_store_fault (p : CpuProgram Unit Unit) (s : S) (h : s.pc = 0x210c14) :
    ∀ t, Step p (runningInput noStack s) t ↔
      t = (runningInput noStack s).setStatus (.Exception "permission fault") := by
  have word : (textMemory noStack.mem).read32 0x210c14 = 0xad028fe2 := by decide +kernel
  have allowed : (textMemory noStack.mem).canExec 0x210c14 4 = true := by decide +kernel
  have decoded : Arm64.decode 0xad028fe2 = some store := by decide +kernel
  have found : p.fetchMem (runningInput noStack s).mem (runningInput noStack s).pc = some store := by
    change p.fetchMem (textMemory noStack.mem) s.pc.toBitVec = _
    rw [h]
    change p.fetchMem (textMemory noStack.mem) 0x210c14 = _
    unfold CpuProgram.fetchMem
    rw [ite_eq_right (by decide),allowed]
    simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,word] using decoded
  intro t
  rw [HOLBridge.DeepMind.step_of_fetch p _ _ _ rfl found (by decide)]
  have data : (runningInput noStack s).mem.canWrite 80 16 = false := by
    change (textMemory noStack.mem).canWrite 80 16 = false
    decide +kernel
  have addr : evalAddrMode (runningInput noStack s) (.Offset .sp 80) = (80,none) := rfl
  have aligned : checkAddrSPAligned (runningInput noStack s) (.Offset .sp 80) = true := by
    change ((0#64 &&& 15) == 0) = true
    decide +kernel
  simp only [store,execInstPure]
  rw [aligned,addr]
  simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,SimdMemSize.bytes]
  rw [data]
  rfl

/-- The positive original guard witness coexists with a unique fault at the
    first original SIMD pair store, using the same source text and caller seed.
    The scoped path's route through that STP still succeeds. -/
theorem first_store_boundary (p : CpuProgram Unit Unit) :
    (∃! t, Step p (runningInput noStack guardEntry) t ∧
      fetchedStep p noStack guardEntry = some (restore guardEntry t)) ∧
    ∃ s v, trace sourceTable 2 guardEntry = some s ∧ s.pc=0x210c14 ∧
      tick sourceTable s = some v ∧
      ∀ t, Step p (runningInput noStack s) t ↔
        t = (runningInput noStack s).setStatus (.Exception "permission fault") := by
  refine ⟨original_guard_step p _ _ at_guard.1,?_⟩
  have suffix : trace sourceTable 2 guardEntry = some cmpState ∧
      tick sourceTable cmpState = some storedState ∧ tick sourceTable storedState = some finalFFT := by
    rw [checkedTable]
    exact ⟨rfl,rfl,rfl⟩
  have two := suffix.1
  have next := suffix.2.1
  obtain ⟨k,w,pc,_⟩ := comparison_state guardEntry at_guard.1 at_guard.2.1 at_guard.2.2
  have same := Option.some.inj (two.symm.trans w)
  rw [←same] at pc
  exact ⟨cmpState,storedState,two,pc,next,original_store_fault p cmpState pc⟩

#print axioms first_store_boundary
end RoundFour.FFT
