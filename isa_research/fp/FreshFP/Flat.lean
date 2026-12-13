import FreshFP.FFTW

namespace FreshFP

def zeroCaller : Caller := ⟨fun _ => 0,fun _ => 0,fun _ => 0,0x450000,0,0,0⟩

def expectedByte (i : Nat) : UInt8 :=
  (fftwExpected[i/8]! >>> (8*(i%8)).toUInt64).toUInt8

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem storedBytes : ∀ i : Fin 136,
    lookup (outBase+i.val.toUInt64) fftwFinal.bytes = some (expectedByte i.val) := by decide +kernel

theorem outputBytes (c : Caller) (i : Fin 136) :
    postMem fftw fftwFinal c (outBase+i.val.toUInt64) = expectedByte i.val := by
  simp [postMem,storedBytes]

end FreshFP
