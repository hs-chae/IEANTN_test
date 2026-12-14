import RawCompatible

namespace RawAdd
open SemanticFP SemanticFP.Arm FreshFP ExactTiny

def scalarStep (raw : BitVec 32) (s : Strict.State) : Option Strict.State := do
  let some (.add,d,n,m) := OriginalClosure.Scalar.Raw.decode (some raw) | none
  scalarWith RawAdd.lane d n m s

def vectorStep (raw : BitVec 32) (s : FFTCore.S) : Option FFTCore.S := do
  let (d,n,m,count) ← OriginalClosure.Vector.resolve .add raw
  guard (count=2)
  fftWith RawAdd.lane true d n m s

theorem scalar_result {raw d n m w t} (s : Strict.State)
    (dec : OriginalClosure.Scalar.Raw.decode (some raw)=some (.add,d,n,m)) (al : s.pc.toNat%4=0)
    (result : RawAdd.lane s.v[n]! s.v[m]! s.fpsr=some (w,t)) :
    scalarStep raw s=some {s with pc:=s.pc+4,v:=s.v.set! d w,fpsr:=t} := by
  simp [scalarStep,dec,scalarWith,al,result]

theorem vector_result {raw d n m lo hi q t} (s : FFTCore.S)
    (dec : OriginalClosure.Vector.resolve .add raw=some (d,n,m,2)) (al : s.pc.toNat%4=0)
    (l : RawAdd.lane s.lo[n]! s.lo[m]! s.fpsr=some (lo,q))
    (h : RawAdd.lane s.hi[n]! s.hi[m]! q=some (hi,t)) :
    vectorStep raw s=some {FFTCore.vw {s with pc:=s.pc+4} d lo hi with fpsr:=t} := by
  simp [vectorStep,dec,fftWith,al,l,h]

theorem scalar_total {raw d n m} (s : Strict.State)
    (dec : OriginalClosure.Scalar.Raw.decode (some raw)=some (.add,d,n,m)) (al : s.pc.toNat%4=0) :
    ∃ w mask, Allowed mask ∧ scalarStep raw s=some {s with pc:=s.pc+4,v:=s.v.set! d w,fpsr:=s.fpsr ||| mask} := by
  obtain ⟨w,mask,h,done⟩ := raw_total s.v[n]! s.v[m]! s.fpsr
  exact ⟨w,mask,h,scalar_result s dec al done⟩

theorem vector_total {raw d n m} (s : FFTCore.S)
    (dec : OriginalClosure.Vector.resolve .add raw=some (d,n,m,2)) (al : s.pc.toNat%4=0) :
    ∃ lo hi a b, Allowed a ∧ Allowed b ∧ vectorStep raw s=some
      {FFTCore.vw {s with pc:=s.pc+4} d lo hi with fpsr:=(s.fpsr ||| a) ||| b} := by
  obtain ⟨lo,a,ax,l⟩ := raw_total s.lo[n]! s.lo[m]! s.fpsr
  obtain ⟨hi,b,bx,h⟩ := raw_total s.hi[n]! s.hi[m]! (s.fpsr ||| a)
  exact ⟨lo,hi,a,b,ax,bx,vector_result s dec al l h⟩

theorem scalar_no_new_underflow {raw d n m} (s t : Strict.State)
    (dec : OriginalClosure.Scalar.Raw.decode (some raw)=some (.add,d,n,m)) (al : s.pc.toNat%4=0)
    (done : scalarStep raw s=some t) : t.fpsr.testBit 3=s.fpsr.testBit 3 := by
  obtain ⟨w,m,h,eq⟩ := raw_total s.v[n]! s.v[m]! s.fpsr
  have st := Option.some.inj (done.symm.trans (scalar_result s dec al eq))
  rw [st]; exact preserved_bit eq 3 (by decide)

theorem vector_no_new_underflow {raw d n m} (s t : FFTCore.S)
    (dec : OriginalClosure.Vector.resolve .add raw=some (d,n,m,2)) (al : s.pc.toNat%4=0)
    (done : vectorStep raw s=some t) : t.fpsr.testBit 3=s.fpsr.testBit 3 := by
  obtain ⟨lo,a,_,l⟩ := raw_total s.lo[n]! s.lo[m]! s.fpsr
  obtain ⟨hi,b,_,h⟩ := raw_total s.hi[n]! s.hi[m]! (s.fpsr ||| a)
  rw [Option.some.inj (done.symm.trans (vector_result s dec al l h))]
  exact (preserved_bit h 3 (by decide)).trans (preserved_bit l 3 (by decide))

theorem scalar_preserve {d n m s f} (old : scalarWith AddOverflow.lane d n m s=some f) :
    scalarWith RawAdd.lane d n m s=some f := by
  by_cases al : s.pc.toNat%4=0
  · cases eq : AddOverflow.lane s.v[n]! s.v[m]! s.fpsr with
    | none => simp [scalarWith,al,eq] at old
    | some pair =>
      obtain ⟨w,t⟩ := pair
      simpa [scalarWith,al,preserves eq] using (by simpa [scalarWith,al,eq] using old :
        ({s with pc:=s.pc+4,v:=s.v.set! d w,fpsr:=t}:Strict.State)=f)
  · simp [scalarWith,al] at old

theorem fft_preserve {both d n m s f} (old : fftWith AddOverflow.lane both d n m s=some f) :
    fftWith RawAdd.lane both d n m s=some f := by
  by_cases al : s.pc.toNat%4=0
  · cases lo : AddOverflow.lane s.lo[n]! s.lo[m]! s.fpsr with
    | none => simp [fftWith,al,lo] at old
    | some pair =>
      obtain ⟨v,t⟩ := pair
      cases both with
      | false => simpa [fftWith,al,preserves lo] using (by simpa [fftWith,al,lo] using old :
                  ({FFTCore.vw {s with pc:=s.pc+4} d v 0 with fpsr:=t}:FFTCore.S)=f)
      | true =>
        cases hi : AddOverflow.lane s.hi[n]! s.hi[m]! t with
        | none => simp [fftWith,al,lo,hi] at old
        | some pair =>
          obtain ⟨w,p⟩ := pair
          simpa [fftWith,al,preserves lo,preserves hi] using (by simpa [fftWith,al,lo,hi] using old :
            ({FFTCore.vw {s with pc:=s.pc+4} d v w with fpsr:=p}:FFTCore.S)=f)
  · simp [fftWith,al] at old

end RawAdd
