import OverflowExamples
import OverflowObserve

namespace AddOverflow
open FreshFP SemanticFP
set_option maxRecDepth 131072
set_option maxHeartbeats 3000000

def scalarFixture (fpsr : Nat) : Strict.State := {RoundFifteen.scalar with
  v := ((Array.replicate 32 0).set! 2 0x7fefffffffffffff).set! 0 0x7c90000000000000
  fpsr := fpsr}

def vectorFixture (fpsr : Nat) : FFTCore.S := {RoundFifteen.vector with
  lo := ((Array.replicate 32 0).set! 4 0x7fefffffffffffff).set! 2 0x7c90000000000000
  hi := ((Array.replicate 32 0).set! 4 0xffefffffffffffff).set! 2 0xfc90000000000000
  fpsr := fpsr}

theorem scalar_physical (fpsr : Nat) :
    let s := scalarFixture fpsr
    OriginalClosure.Scalar.wordAt strictNu ((s.pc-strictNu.textBase).toNat/4)=
        some 0x1e602840 ∧
    scalarStep 0x1e602840 s=some {s with
      pc:=0x400028
      v:=s.v.set! 0 0x7ff0000000000000
      fpsr:=(fpsr ||| 4) ||| 16} := by
  dsimp only
  constructor
  · rw [show (scalarFixture fpsr).pc=(0x400024:UInt64) from rfl]
    decide +kernel
  · apply scalar_result (n:=2) (m:=0) (s:=scalarFixture fpsr)
    · decide +kernel
    · exact (by decide : RoundFifteen.scalar.pc.toNat%4=0)
    · exact plus_tie fpsr

theorem vector_physical (fpsr : Nat) :
    let s := vectorFixture fpsr
    OriginalClosure.Scalar.wordAt FFTCore.vectorLayout.im ((s.pc-FFTCore.vectorLayout.im.textBase).toNat/4)=
        some 0x4e62d480 ∧
    vectorStep 0x4e62d480 s=some {FFTCore.vw {s with pc:=0x210b38} 0 0x7ff0000000000000 0xfff0000000000000
      with fpsr:=(fpsr ||| 4) ||| 16} := by
  dsimp only
  constructor
  · change OriginalClosure.Scalar.wordAt FFTCore.vectorLayout.im
        (((0x210b34:UInt64)-FFTCore.vectorLayout.im.textBase).toNat/4)=some 0x4e62d480
    decide +kernel
  · have hi : lane 0xffefffffffffffff 0xfc90000000000000 ((fpsr ||| 4) ||| 16)=
        some (0xfff0000000000000,(fpsr ||| 4) ||| 16) := by
      simpa [Nat.or_assoc] using minus_tie ((fpsr ||| 4) ||| 16)
    exact vector_result (vectorFixture fpsr) (OriginalClosure.Vector.resolves .add 0 4 2)
      (by decide : RoundFifteen.vector.pc.toNat%4=0) (plus_tie fpsr) hi

end AddOverflow
