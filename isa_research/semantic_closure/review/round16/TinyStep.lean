import TinyWords
import OriginalClosure.ScalarRawApplications
import OriginalClosure.VectorAgreement

namespace ExactTiny
open SemanticFP SemanticFP.Arm FreshFP

def oldLane (x y : UInt64) (fpsr : Nat) : Option (UInt64 × Nat) := do
  let (v,ix) ← sourceBinary .add x y
  return (v,RegisterSource.inexactFPSR fpsr ix)

def lane (x y : UInt64) (fpsr : Nat) :=
  if Domain x y then add 0 x y fpsr else oldLane x y fpsr

theorem new_lane (x y : UInt64) (status : Nat) (dom : Domain x y) :
    lane x y status=some (bits (decide (sum x y<0)) (fraction x y),status) := by
  simp [lane,dom,accepted _ _ _ dom]

theorem old_lane (x y : UInt64) (status : Nat) (ok : admissible .add x y) :
    lane x y status=oldLane x y status := by
  exact if_neg (fun h => disjoint _ _ h ok)

theorem preserve_success {x y fpsr a} (old : oldLane x y fpsr=some a) : lane x y fpsr=some a := by
  by_cases d : Domain x y
  · simp [oldLane,old_fails x y d] at old
  · simpa [lane,d] using old

abbrev Lane := UInt64 → UInt64 → Nat → Option (UInt64 × Nat)

def scalarWith (evalLane : Lane) (d n m : Nat) (s : Strict.State) : Option Strict.State := do
  guard (s.pc.toNat%4=0)
  let (v,t) ← evalLane s.v[n]! s.v[m]! s.fpsr
  return {s with pc:=s.pc+4,v:=s.v.set! d v,fpsr:=t}

def fftWith (evalLane : Lane) (both : Bool) (d n m : Nat) (s : FFTCore.S) : Option FFTCore.S := do
  guard (s.pc.toNat%4=0)
  let (v,t) ← evalLane s.lo[n]! s.lo[m]! s.fpsr
  let (hi,status) ← if both then evalLane s.hi[n]! s.hi[m]! t else some (0,t)
  return {FFTCore.vw {s with pc:=s.pc+4} d v hi with fpsr:=status}

theorem scalar_preserves {d n m s f} (done : scalarWith oldLane d n m s=some f) :
    scalarWith lane d n m s=some f := by
  by_cases al : s.pc.toNat%4=0
  · cases low : oldLane s.v[n]! s.v[m]! s.fpsr with
    | none => simp [scalarWith,al,low] at done
    | some z =>
      obtain ⟨v,t⟩ := z
      simpa [scalarWith,al,preserve_success low] using
        (by simpa [scalarWith,al,low] using done :
          ({s with pc:=s.pc+4,v:=s.v.set! d v,fpsr:=t}:Strict.State)=f)
  · simp [scalarWith,al] at done

theorem fft_preserves {both d n m s f} (done : fftWith oldLane both d n m s=some f) :
    fftWith lane both d n m s=some f := by
  by_cases al : s.pc.toNat%4=0
  · cases low : oldLane s.lo[n]! s.lo[m]! s.fpsr with
    | none => simp [fftWith,al,low] at done
    | some z =>
      rcases z with ⟨v,t⟩
      cases both with
      | false => simpa [fftWith,al,preserve_success low] using (by simpa [fftWith,al,low] using done :
                  ({FFTCore.vw {s with pc:=s.pc+4} d v 0 with fpsr:=t}:FFTCore.S)=f)
      | true =>
        cases high : oldLane s.hi[n]! s.hi[m]! t with
        | none => simp [fftWith,al,low,high] at done
        | some result =>
          obtain ⟨h,p⟩ := result
          simpa [fftWith,al,preserve_success low,preserve_success high] using
            (by simpa [fftWith,al,low,high] using done :
             ({FFTCore.vw {s with pc:=s.pc+4} d v h with fpsr:=p}:FFTCore.S)=f)
  · simp [fftWith,al] at done

/-- Decode the scalar ADD operands from the supplied Arm binary64 instruction. -/
def scalarStep (raw : BitVec 32) (s : Strict.State) : Option Strict.State := do
  let some (.add,d,n,m) := OriginalClosure.Scalar.Raw.decode (some raw) | none
  scalarWith lane d n m s

/-- Both lanes read the original operands, and the upper lane receives the
    status produced by the lower. Other forms fail this typed FADD decoder. -/
def vectorStep (raw : BitVec 32) (s : FFTCore.S) : Option FFTCore.S := do
  let (d,n,m,count) ← OriginalClosure.Vector.resolve .add raw
  guard (count=2)
  fftWith lane true d n m s

theorem scalar_new {raw d n m} (s : Strict.State)
    (decoded : OriginalClosure.Scalar.Raw.decode (some raw)=some (.add,d,n,m))
    (al : s.pc.toNat%4=0) (dom : Domain s.v[n]! s.v[m]!) :
    scalarStep raw s=some {s with
      pc := s.pc+4
      v := s.v.set! d (bits (decide (sum s.v[n]! s.v[m]!<0)) (fraction s.v[n]! s.v[m]!))
      fpsr := s.fpsr} := by
  simp [scalarStep,decoded,scalarWith,al,new_lane _ _ _ dom]

theorem vector_new {raw d n m} (s : FFTCore.S) {a b t u}
    (decoded : OriginalClosure.Vector.resolve .add raw=some (d,n,m,2))
    (al : s.pc.toNat%4=0) (lo : lane s.lo[n]! s.lo[m]! s.fpsr=some (a,t))
    (hi : lane s.hi[n]! s.hi[m]! t=some (b,u)) :
    vectorStep raw s=some {FFTCore.vw {s with pc:=s.pc+4} d a b with fpsr:=u} := by
  simp [vectorStep,decoded,fftWith,al,lo,hi]

end ExactTiny
