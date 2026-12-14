import OriginalClosure.FFTGuard

namespace OriginalClosure.FFTApplication
open FreshFP FreshFP.FFTCore SemanticFP FFTWPoly ZeroFreeFFT
open OriginalClosure.FFTMask
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private def afterCmp : S := (trace fftOps 13 c17_206).getD c17_206
private def afterStore : S := (trace fftOps 14 c17_206).getD c17_206

private theorem suffix :
    trace sourceTable 2 guardEntry = some afterCmp ∧
    tick sourceTable afterCmp = some afterStore ∧
    tick sourceTable afterStore = some finalFFT := by rw [checkedTable]; exact ⟨rfl,rfl,rfl⟩

theorem terminal_flags : finalFFT.pc = 0x210c1c ∧
    finalFFT.flags = cmpFlags (clear (xr guardEntry 8)) maxFinite := by
  obtain ⟨u,h,pc,flags⟩ := comparison_state guardEntry at_guard.1 at_guard.2.1 at_guard.2.2
  have same := Option.some.inj (h.symm.trans suffix.1)
  subst u
  have frame := two_store_frame _ _ _ pc suffix.2.1 suffix.2.2
  exact ⟨frame.1,frame.2.trans flags⟩

theorem finite_entry : (xr guardEntry 8).toNat / 2^52 % 2048 ≠ 2047 := by decide +kernel

private theorem appendOne {step : S → Option S} {valid : S → Prop} {n : Nat} {a b c : S}
    (path : Path step valid n a b) (admit : valid b) (last : step b = some c) :
    Path step valid (n+1) a c := by
  induction path with
  | stop => exact .next admit last (.stop c)
  | next h e _ ih => exact .next h e (ih admit last)

theorem taken (seed : Arm64.CpuState Unit Unit) :
    mixedStep seed finalFFT = some {finalFFT with pc := 0x210c28} := by
  have finalpc := terminal_flags.1
  have next := branch_dispatch finalFFT finalpc (xr guardEntry 8) terminal_flags.2
  rw [ite_eq_left finite_entry] at next
  have align : finalFFT.pc.toNat%4 = 0 := by rw [finalpc]; decide
  have fetch : sourceTable[(finalFFT.pc-vectorLayout.im.textBase).toNat/4]?.join =
    some (.jump (some 13) false 12) := by rw [finalpc]; decide +kernel
  rw [mixed_agrees]
  have old : FFT.step vectorLayout sourceTable finalFFT = tick sourceTable finalFFT := by
    simp [FFT.step,FFT.current,align,fetch,tick]
  exact old.trans next

theorem checked_guard_and_result (seed : Arm64.CpuState Unit Unit) :
    Path (mixedStep seed) (FFT.valid vectorLayout sourceTable) 4955 concreteEntry guardEntry ∧
    Path (mixedStep seed) (FFT.valid vectorLayout sourceTable) 4960 concreteEntry
      {finalFFT with pc := 0x210c28} ∧
    FFTError.Enclosed (coeff {finalFFT with pc := 0x210c28}) ∧
    PolynomialCertificate 16 canonicalReal := by
  have upto := (paths seed).mpr (FFT.path_of_trace strictFFTBody)
  have pc := terminal_flags.1
  have fetch : sourceTable[(finalFFT.pc-vectorLayout.im.textBase).toNat/4]?.join =
    some (.jump (some 13) false 12) := by rw [pc]; decide +kernel
  have valid : FFT.valid vectorLayout sourceTable finalFFT := by simp [FFT.valid,FFT.formatValid,FFT.roundingValid,FFT.current,fetch]
  have finished := appendOne upto valid (taken seed)
  obtain ⟨error,poly⟩ := readback seed upto
  exact ⟨reaches_guard seed,finished,error,poly⟩

end OriginalClosure.FFTApplication
