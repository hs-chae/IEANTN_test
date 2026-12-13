import FreshFP.Strict

namespace FreshFP.Strict

/-- The first adjacent FADD/FSUB pair in the actual n1_8 codelet starts at 0x210d44. -/
def fftState (x y : UInt64) : State :=
  let s := entry fftPair 0
  {s with v := (s.v.set! 3 x).set! 4 y}

def tieEntry := fftState 0x3ff0000000000000 0x3ca0000000000000

def tieResult := (trace fftPair (table fftPair) 2 tieEntry).getD tieEntry

theorem genuineFftTie :
    trace fftPair (table fftPair) 2 tieEntry = some tieResult ∧
    tieResult.pc = 0x210d4c ∧ tieResult.v[5]! = 0x3ff0000000000000 ∧
    tieResult.v[3]! = 0x3fefffffffffffff ∧ tieResult.fpsr = 16 := by decide +kernel

theorem fftPairDecoded : table fftPair = #[some (.bin .add 5 3 4), some (.bin .sub 3 3 4)] :=
  by decide +kernel

end FreshFP.Strict
