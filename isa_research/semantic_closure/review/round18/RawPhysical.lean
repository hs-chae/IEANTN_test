import RawAccuracy
import RawMachine
import RawOrder
import OverflowPhysical

namespace RawAdd
open SemanticFP SemanticFP.Arm SemanticFP.UnpackSource ExactTiny FreshFP
set_option exponentiation.threshold 2048
set_option maxRecDepth 65536

def qnan : UInt64 := 0x7ff8000000000011
def snan : UInt64 := 0xfff0000000000023
def propagated : UInt64 := 0xfff8000000000023

theorem q_class : (unpack qnan false).cls=.qnan := by rw [cases64]; decide +kernel
theorem s_class : (unpack snan false).cls=.snan := by rw [cases64]; decide +kernel

theorem second_signal (fpsr : Nat) : lane qnan snan fpsr=some (propagated,fpsr ||| 1) := by
  rw [lane,source_eq,expected]
  simp only [nanWord,q_class,s_class,reduceCtorEq,ite_false,ite_true]
  rfl

theorem lower_two_units (fpsr : Nat) : lane 1 1 fpsr=some (2,fpsr) := by
  have one : Finite 1 := (finite_iff _).2 (by decide)
  have count : counts 1=1 := by decide +kernel
  have val : sum 1 1=2*unit := by rw [sum,finite_units one,count]; push_cast; ring
  have positive : 0 < sum 1 1 := by rw [val]; exact mul_pos (by norm_num) unit_pos
  have absval := abs_of_pos positive
  have small : |sum 1 1|<pow2 (-1022) := by rw [absval,val,←normal_cutoff]; exact mul_lt_mul_of_pos_right (by norm_num) unit_pos
  have f : frac 1 1=2 := by rw [frac,count]; decide
  have ok := (finite_nonzero one one positive.ne' fpsr).trans (tiny_word one one (abs_pos.mpr positive.ne') small fpsr)
  simpa only [not_lt_of_ge positive.le,decide_false,f,show bits false 2=2 from rfl] using ok

def scalarFixture (fpsr : Nat) : Strict.State := {RoundFifteen.scalar with
  v:=((Array.replicate 32 0).set! 2 qnan).set! 0 snan
  fpsr:=fpsr}

def vectorFixture (fpsr : Nat) : FFTCore.S := {RoundFifteen.vector with
  lo:=((Array.replicate 32 0).set! 4 1).set! 2 1
  hi:=((Array.replicate 32 0).set! 4 qnan).set! 2 snan
  fpsr:=fpsr}

theorem scalar_site (fpsr : Nat) :
    let s := scalarFixture fpsr
    OriginalClosure.Scalar.wordAt strictNu ((s.pc-strictNu.textBase).toNat/4)=some 0x1e602840 ∧
    scalarStep 0x1e602840 s=some {s with
      pc:=0x400028
      v:=s.v.set! 0 propagated
      fpsr:=fpsr ||| 1} := by
  dsimp only
  refine ⟨(AddOverflow.scalar_physical fpsr).1,?_⟩
  apply scalar_result (d:=0) (n:=2) (m:=0) (s:=scalarFixture fpsr)
  · decide +kernel
  · exact (by decide : RoundFifteen.scalar.pc.toNat%4=0)
  · exact second_signal fpsr

theorem vector_site (fpsr : Nat) :
    let s := vectorFixture fpsr
    OriginalClosure.Scalar.wordAt FFTCore.vectorLayout.im ((s.pc-FFTCore.vectorLayout.im.textBase).toNat/4)=some 0x4e62d480 ∧
    vectorStep 0x4e62d480 s=some {FFTCore.vw {s with pc:=0x210b38} 0 2 propagated with fpsr:=fpsr ||| 1} := by
  dsimp only
  refine ⟨(AddOverflow.vector_physical fpsr).1,?_⟩
  exact vector_result (vectorFixture fpsr) (OriginalClosure.Vector.resolves .add 0 4 2)
    (by decide : RoundFifteen.vector.pc.toNat%4=0) (lower_two_units fpsr) (second_signal fpsr)

end RawAdd
