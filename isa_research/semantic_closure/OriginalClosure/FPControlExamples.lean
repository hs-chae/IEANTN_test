import OriginalClosure.FPControlExecute

namespace OriginalClosure.FPControl
open SemanticFP UnpackSource

private def quietNaN : UInt64 := 0x7ff8000000000000

private theorem left_denorm : (unpack 1 true).inputDenorm=true := by rw [flush_event]; decide
private theorem right_quiet (fz : Bool) : (unpack quietNaN fz).cls=.qnan := by
  rw [cases64]
  have e : expField quietNaN=2047 := by decide
  have f : fracField quietNaN ≠ 0 := by decide
  have hi : (fracField quietNaN).testBit 51=true := by decide
  simp [e,f,hi]

/-- IDE and IOE both enabled: the flushed input comes before processing the other NaN. -/
theorem denorm_first : compareEffect 1 quietNaN true 0x01008100 0=.trap .denorm 0 := by
  rw [signaling]
  have fz : (RegisterSource.controls 0x01008100).flush=true := by rw [RegisterSource.controls_eq]; decide
  have ide : (0x01008100 : Nat).testBit 15=true := by decide
  simp [fz,left_denorm,ide]

/-- If only IOE is enabled, the invalid trap observes the previously committed IDC. -/
theorem invalid_after_idc : compareEffect 1 quietNaN true 0x01000100 0=.trap .invalid 128 := by
  rw [signaling]
  have fz : (RegisterSource.controls 0x01000100).flush=true := by rw [RegisterSource.controls_eq]; decide
  have ide : (0x01000100 : Nat).testBit 15=false := by decide
  have ioe : (0x01000100 : Nat).testBit 8=true := by decide
  simp [fz,left_denorm,ide,ioe,right_quiet,CompareSource.isNaN]

theorem both_sticky : compareEffect 1 quietNaN true 0x01000000 0=.done 3 129 := by
  rw [signaling]
  have fz : (RegisterSource.controls 0x01000000).flush=true := by rw [RegisterSource.controls_eq]; decide
  have ide : (0x01000000 : Nat).testBit 15=false := by decide
  have ioe : (0x01000000 : Nat).testBit 8=false := by decide
  simp [fz,left_denorm,ide,ioe,right_quiet,CompareSource.isNaN]

end OriginalClosure.FPControl
