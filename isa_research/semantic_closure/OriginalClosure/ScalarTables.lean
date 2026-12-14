import OriginalClosure.ScalarFetch

namespace OriginalClosure.Scalar
open FreshFP
set_option maxRecDepth 131072
set_option maxHeartbeats 10000000

theorem nu_bound : bound (nuRow FreshFP.strictNu) (Strict.table FreshFP.strictNu)=true := by
  rw [Strict.checkedDecode]
  decide +kernel

theorem fft_bound : bound (fftRow FFTCore.vectorLayout.im) FFTCore.sourceTable=true := by
  rw [FFTCore.checkedTable]
  decide +kernel

theorem scalar_bound : bound (fftRow FreshFP.Scalar.layout.im) FreshFP.Scalar.ops=true := by
  rw [FreshFP.Scalar.checkedTable]
  decide +kernel

theorem harness_bound : bound (fftRow ScalarProcess.harnessLayout.im) ScalarProcess.executableHarness.val=true := by
  decide +kernel

end OriginalClosure.Scalar
