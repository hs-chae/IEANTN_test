import OverflowStep

namespace AddOverflow
open SemanticFP SemanticFP.Arm ExactTiny FreshFP

private theorem after_overflow {x y} (a : Normal x) (b : Normal y) (fpsr : Nat) :
    ∃ w, AddOverflow.lane x y ((fpsr ||| 4) ||| 16)=some (w,(fpsr ||| 4) ||| 16) := by
  obtain ⟨_,w,ix,ok,_⟩|⟨_,ok⟩ := classified a b ((fpsr ||| 4) ||| 16)
  · cases ix <;> exact ⟨w,by simpa [Nat.or_assoc] using ok⟩
  · exact ⟨_,by simpa [Nat.or_assoc] using ok⟩

private theorem before_overflow {x y} (a : Normal x) (b : Normal y) (fpsr : Nat) :
    ∃ w q, AddOverflow.lane x y fpsr=some (w,q) ∧ (q ||| 4) ||| 16 = (fpsr ||| 4) ||| 16 := by
  obtain ⟨_,w,ix,ok,_⟩|⟨_,ok⟩ := classified a b fpsr
  · cases ix <;> exact ⟨_,_,ok,by simp [Nat.or_assoc]⟩
  · exact ⟨_,_,ok,by simp [Nat.or_assoc]⟩

theorem vector_low_large {raw d n m} (s : FFTCore.S)
    (dec : OriginalClosure.Vector.resolve .add raw=some (d,n,m,2)) (al : s.pc.toNat%4=0)
    (lo : Domain s.lo[n]! s.lo[m]!) (a : Normal s.hi[n]!) (b : Normal s.hi[m]!) :
    ∃ hi, vectorStep raw s=some {FFTCore.vw {s with pc:=s.pc+4} d
      (infinity (decide (sum s.lo[n]! s.lo[m]!<0))) hi with fpsr:=(s.fpsr ||| 4) ||| 16} := by
  obtain ⟨hi,h⟩ := after_overflow a b s.fpsr
  exact ⟨hi,vector_result s dec al (large_word lo _) h⟩

theorem vector_high_large {raw d n m} (s : FFTCore.S)
    (dec : OriginalClosure.Vector.resolve .add raw=some (d,n,m,2)) (al : s.pc.toNat%4=0)
    (a : Normal s.lo[n]!) (b : Normal s.lo[m]!) (hi : Domain s.hi[n]! s.hi[m]!) :
    ∃ lo, vectorStep raw s=some {FFTCore.vw {s with pc:=s.pc+4} d lo
      (infinity (decide (sum s.hi[n]! s.hi[m]!<0))) with fpsr:=(s.fpsr ||| 4) ||| 16} := by
  obtain ⟨lo,q,l,status⟩ := before_overflow a b s.fpsr
  exact ⟨lo,by simpa [status] using vector_result s dec al l (large_word hi q)⟩

end AddOverflow
