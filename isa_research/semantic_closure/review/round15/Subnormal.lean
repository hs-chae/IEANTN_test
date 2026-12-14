import OriginalClosure.ScalarRawApplications
import OriginalClosure.VectorAgreement

namespace RoundFifteen
open FreshFP SemanticFP

def pos : UInt64 := 0x0010000000000001
def neg : UInt64 := 0x8010000000000000
def one : UInt64 := 0x3ff0000000000000

/-- Both binary64 inputs are normal. Their exact positive sum is the least
    nonzero binary64 subnormal. -/
theorem exact_normal_inputs :
    Float64.unpack pos=some ⟨false,2^52+1,-1074⟩ ∧
    Float64.unpack neg=some ⟨true,2^52,-1074⟩ ∧
    Float64.operate .add pos neg=none ∧
    (((2:ℚ)^52+1)*(2:ℚ)^(-1074:ℤ) - (2:ℚ)^52*(2:ℚ)^(-1074:ℤ))=(2:ℚ)^(-1074:ℤ) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  ring

def scalar : Strict.State := {Strict.nuStart with
  pc := 0x400024
  v := ((Array.replicate 32 0).set! 2 pos).set! 0 neg
  fpsr := 0}

def vector : FFTCore.S := {FFTCore.concreteEntry with
  pc := 0x210b34
  lo := ((Array.replicate 32 0).set! 4 pos).set! 2 neg
  hi := ((Array.replicate 32 0).set! 4 one).set! 2 one
  fpsr := 0}

theorem scalar_at : Nu.current strictNu OriginalClosure.FPControl.strictCode scalar=some (.bin .add 0 2 0) := by
  unfold Nu.current
  rw [show OriginalClosure.FPControl.strictCode=Strict.decodedNu from Strict.checkedDecode]
  decide +kernel

theorem vector_at : FFT.current FFTCore.vectorLayout FFTCore.sourceTable vector=some (.bin .add 0 4 2 true) := by
  unfold FFT.current
  rw [FFTCore.checkedTable]
  decide +kernel

theorem scalar_no_step (choice : Bool) :
    OriginalClosure.Scalar.Raw.nu choice scalar=none ∧
    Strict.tick strictNu OriginalClosure.FPControl.strictCode scalar=none := by
  have fail : Strict.tick strictNu OriginalClosure.FPControl.strictCode scalar=none := by
    rw [show OriginalClosure.FPControl.strictCode=Strict.decodedNu from Strict.checkedDecode]
    decide +kernel
  exact ⟨(OriginalClosure.Scalar.Raw.nu_states choice scalar scalar_at).trans fail,fail⟩

theorem vector_no_step (choice : Bool) (seed : BitVec 128) :
    OriginalClosure.Vector.step FFTCore.vectorLayout FFTCore.sourceTable choice seed vector=none ∧
    FFTCore.tickIn FFTCore.vectorLayout FFTCore.sourceTable vector=none := by
  have fail : FFTCore.tickIn FFTCore.vectorLayout FFTCore.sourceTable vector=none := by
    rw [FFTCore.checkedTable]; decide +kernel
  exact ⟨(OriginalClosure.Vector.two_lane_states choice seed vector _ _ _ _ vector_at).trans fail,fail⟩

#print axioms scalar_no_step
#print axioms vector_no_step
end RoundFifteen
