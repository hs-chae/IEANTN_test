import TinyExamples

namespace ExactTiny
open SemanticFP SemanticFP.Arm FreshFP

def tinyWord (x y : UInt64) := bits (decide (sum x y<0)) (fraction x y)

private theorem old_lane_result {x y v ix} (fpsr : Nat) (old : sourceBinary .add x y=some (v,ix)) :
    lane x y fpsr=some (v,if ix then fpsr ||| 16 else fpsr) := by
  apply preserve_success
  cases ix <;> simp [oldLane,old,RegisterSource.inexact_eq,updateFPSR]

theorem vector_low_tiny {raw d n m} (s : FFTCore.S) {v ix}
    (decoded : OriginalClosure.Vector.resolve .add raw=some (d,n,m,2))
    (al : s.pc.toNat%4=0) (tiny : Domain s.lo[n]! s.lo[m]!)
    (old : sourceBinary .add s.hi[n]! s.hi[m]! = some (v,ix)) :
    vectorStep raw s=some {FFTCore.vw {s with pc:=s.pc+4} d (tinyWord s.lo[n]! s.lo[m]!) v with
      fpsr:=if ix then s.fpsr ||| 16 else s.fpsr} :=
  vector_new s decoded al (new_lane _ _ _ tiny) (old_lane_result s.fpsr old)

theorem vector_high_tiny {raw d n m} (s : FFTCore.S) {v ix}
    (decoded : OriginalClosure.Vector.resolve .add raw=some (d,n,m,2))
    (al : s.pc.toNat%4=0) (old : sourceBinary .add s.lo[n]! s.lo[m]! = some (v,ix))
    (tiny : Domain s.hi[n]! s.hi[m]!) :
    vectorStep raw s=some {FFTCore.vw {s with pc:=s.pc+4} d v (tinyWord s.hi[n]! s.hi[m]!) with
      fpsr:=if ix then s.fpsr ||| 16 else s.fpsr} :=
  vector_new s decoded al (old_lane_result s.fpsr old) (new_lane _ _ _ tiny)

theorem vector_both_tiny {raw d n m} (s : FFTCore.S)
    (decoded : OriginalClosure.Vector.resolve .add raw=some (d,n,m,2))
    (al : s.pc.toNat%4=0) (lo : Domain s.lo[n]! s.lo[m]!) (hi : Domain s.hi[n]! s.hi[m]!) :
    vectorStep raw s=some {FFTCore.vw {s with pc:=s.pc+4} d (tinyWord s.lo[n]! s.lo[m]!)
      (tinyWord s.hi[n]! s.hi[m]!) with fpsr:=s.fpsr} :=
  vector_new s decoded al (new_lane _ _ _ lo) (new_lane _ _ _ hi)

theorem nondefault_rejected (fpcr : UInt32) (different : fpcr≠0) (x y : UInt64) (fpsr : Nat) :
    add fpcr x y fpsr=none := by simp [add,different]

#print axioms vector_low_tiny
#print axioms vector_high_tiny
#print axioms vector_both_tiny
end ExactTiny
