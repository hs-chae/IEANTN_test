import OriginalClosure.TinyWorkload
import TinyExamples

namespace OriginalClosure.TinyWorkload
open RoundFifteen FreshFP SemanticFP
set_option maxRecDepth 131072

theorem scalar_fetch : Scalar.wordAt strictNu ((RoundFifteen.scalar.pc-strictNu.textBase).toNat/4)=some 0x1e602840 := by decide +kernel

theorem vector_fetch : Scalar.wordAt FFTCore.vectorLayout.im
    ((RoundFifteen.vector.pc-FFTCore.vectorLayout.im.textBase).toNat/4)=some 0x4e62d480 ∧
    Scalar.Raw.decode (some 0x4e62d480)=none := by decide +kernel

theorem scalar_repaired (choice : Bool) :
    nu choice RoundFifteen.scalar=some {RoundFifteen.scalar with pc:=0x400028,v:=RoundFifteen.scalar.v.set! 0 1} := by
  simp only [nu,(scalar_no_step choice).1,Option.orElse_none,scalar_fetch]
  exact ExactTiny.scalar_real_word 0

theorem vector_repaired (choice : Bool) (seed : BitVec 128) :
    vector choice seed RoundFifteen.vector=some {FFTCore.vw {RoundFifteen.vector with pc:=0x210b38}
      0 1 0x4000000000000000 with fpsr:=0} := by
  have old : Dup.step choice seed RoundFifteen.vector=none := by
    rw [Dup.step_eq,←Vector.vector_step choice seed]
    exact (vector_no_step choice seed).1
  rw [vector,old]
  change fftAdd FFTCore.vectorLayout RoundFifteen.vector=_
  unfold fftAdd
  rw [vector_fetch.1]
  change (match Scalar.Raw.decode (some 0x4e62d480) with
    | some (.add,d,n,m) => ExactTiny.fftWith ExactTiny.lane false d n m RoundFifteen.vector
    | _ => ExactTiny.vectorStep 0x4e62d480 RoundFifteen.vector)=_
  rw [vector_fetch.2]
  exact ExactTiny.vector_real_word 0

end OriginalClosure.TinyWorkload
