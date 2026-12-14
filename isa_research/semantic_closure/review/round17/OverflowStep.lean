import OverflowAdd

namespace AddOverflow
open SemanticFP SemanticFP.Arm FreshFP ExactTiny

def scalarStep (raw : BitVec 32) (s : Strict.State) : Option Strict.State := do
  let some (.add,d,n,m) := OriginalClosure.Scalar.Raw.decode (some raw) | none
  scalarWith AddOverflow.lane d n m s

def vectorStep (raw : BitVec 32) (s : FFTCore.S) : Option FFTCore.S := do
  let (d,n,m,count) ← OriginalClosure.Vector.resolve .add raw
  guard (count=2)
  fftWith AddOverflow.lane true d n m s

theorem scalar_result {raw d n m w t} (s : Strict.State)
    (dec : OriginalClosure.Scalar.Raw.decode (some raw)=some (.add,d,n,m)) (al : s.pc.toNat%4=0)
    (result : AddOverflow.lane s.v[n]! s.v[m]! s.fpsr=some (w,t)) :
    scalarStep raw s=some {s with pc:=s.pc+4,v:=s.v.set! d w,fpsr:=t} := by
  simp [scalarStep,dec,scalarWith,al,result]

theorem vector_result {raw d n m lo hi q t} (s : FFTCore.S)
    (dec : OriginalClosure.Vector.resolve .add raw=some (d,n,m,2)) (al : s.pc.toNat%4=0)
    (l : AddOverflow.lane s.lo[n]! s.lo[m]! s.fpsr=some (lo,q))
    (h : AddOverflow.lane s.hi[n]! s.hi[m]! q=some (hi,t)) :
    vectorStep raw s=some {FFTCore.vw {s with pc:=s.pc+4} d lo hi with fpsr:=t} := by
  simp [vectorStep,dec,fftWith,al,l,h]

theorem scalar_normal {raw d n m} (s : Strict.State)
    (dec : OriginalClosure.Scalar.Raw.decode (some raw)=some (.add,d,n,m)) (al : s.pc.toNat%4=0)
    (x : Normal s.v[n]!) (y : Normal s.v[m]!) :
    ∃ w t, scalarStep raw s=some {s with pc:=s.pc+4,v:=s.v.set! d w,fpsr:=t} := by
  obtain ⟨w,t,ok⟩ := total x y s.fpsr
  exact ⟨w,t,scalar_result s dec al ok⟩

theorem vector_normal {raw d n m} (s : FFTCore.S)
    (dec : OriginalClosure.Vector.resolve .add raw=some (d,n,m,2)) (al : s.pc.toNat%4=0)
    (a : Normal s.lo[n]!) (b : Normal s.lo[m]!) (c : Normal s.hi[n]!) (e : Normal s.hi[m]!) :
    ∃ lo hi t, vectorStep raw s=some {FFTCore.vw {s with pc:=s.pc+4} d lo hi with fpsr:=t} := by
  obtain ⟨lo,q,l⟩ := total a b s.fpsr
  obtain ⟨hi,t,h⟩ := total c e q
  exact ⟨lo,hi,t,vector_result s dec al l h⟩

theorem scalar_overflow {raw d n m} (s : Strict.State)
    (dec : OriginalClosure.Scalar.Raw.decode (some raw)=some (.add,d,n,m)) (al : s.pc.toNat%4=0)
    (big : Domain s.v[n]! s.v[m]!) :
    scalarStep raw s=some {s with
      pc:=s.pc+4
      v:=s.v.set! d (infinity (decide (sum s.v[n]! s.v[m]!<0)))
      fpsr:=(s.fpsr ||| 4) ||| 16} := scalar_result s dec al (large_word big _)

theorem vector_both_overflow {raw d n m} (s : FFTCore.S)
    (dec : OriginalClosure.Vector.resolve .add raw=some (d,n,m,2)) (al : s.pc.toNat%4=0)
    (lo : Domain s.lo[n]! s.lo[m]!) (hi : Domain s.hi[n]! s.hi[m]!) :
    vectorStep raw s=some {FFTCore.vw {s with pc:=s.pc+4} d (infinity (decide (sum s.lo[n]! s.lo[m]!<0)))
      (infinity (decide (sum s.hi[n]! s.hi[m]!<0))) with fpsr:=(s.fpsr ||| 4) ||| 16} := by
  simpa [Nat.or_assoc] using vector_result s dec al (large_word lo _) (large_word hi _)

theorem scalar_preserve {d n m s f} (old : scalarWith ExactTiny.lane d n m s=some f) :
    scalarWith AddOverflow.lane d n m s=some f := by
  by_cases al : s.pc.toNat%4=0
  · cases eq : ExactTiny.lane s.v[n]! s.v[m]! s.fpsr with
    | none => simp [scalarWith,al,eq] at old
    | some pair =>
      obtain ⟨w,t⟩ := pair
      simpa [scalarWith,al,preserves eq] using (by simpa [scalarWith,al,eq] using old :
        ({s with pc:=s.pc+4,v:=s.v.set! d w,fpsr:=t}:Strict.State)=f)
  · simp [scalarWith,al] at old

theorem fft_preserve {both d n m s f} (old : fftWith ExactTiny.lane both d n m s=some f) :
    fftWith AddOverflow.lane both d n m s=some f := by
  by_cases al : s.pc.toNat%4=0
  · cases lo : ExactTiny.lane s.lo[n]! s.lo[m]! s.fpsr with
    | none => simp [fftWith,al,lo] at old
    | some pair =>
      obtain ⟨v,t⟩ := pair
      cases both with
      | false => simpa [fftWith,al,preserves lo] using (by simpa [fftWith,al,lo] using old :
                  ({FFTCore.vw {s with pc:=s.pc+4} d v 0 with fpsr:=t}:FFTCore.S)=f)
      | true =>
        cases hi : ExactTiny.lane s.hi[n]! s.hi[m]! t with
        | none => simp [fftWith,al,lo,hi] at old
        | some pair =>
          obtain ⟨w,p⟩ := pair
          simpa [fftWith,al,preserves lo,preserves hi] using (by simpa [fftWith,al,lo,hi] using old :
            ({FFTCore.vw {s with pc:=s.pc+4} d v w with fpsr:=p}:FFTCore.S)=f)
  · simp [fftWith,al] at old

end AddOverflow
