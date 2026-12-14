import OverflowMixed

namespace AddOverflow
open SemanticFP SemanticFP.Arm SemanticFP.UnpackSource FreshFP ExactTiny

theorem infinity_iff {x y w old t} (a : Normal x) (b : Normal y)
    (actual : AddOverflow.lane x y old=some (w,t)) :
    (unpack w false).cls=.infinity ↔ overflowMidpoint≤|sum x y| := by
  obtain ⟨small,v,ix,ok,finite,_⟩|⟨big,ok⟩ := classified a b old
  · have eq := congrArg Prod.fst (Option.some.inj (actual.symm.trans ok))
    change w=v at eq; subst w
    simp [not_le_of_gt small]
    rcases finite with z|z <;> rw [z] <;> decide
  · have eq := congrArg Prod.fst (Option.some.inj (actual.symm.trans ok))
    change w=infinity _ at eq
    rw [eq,(infinity_fields _).1]
    simp [big]

/-- A caller that observes only the returned OFC bit can recognize overflow
    exactly when its entering OFC was clear. Existing sticky bits persist. -/
theorem status_observer {x y w old t} (a : Normal x) (b : Normal y)
    (actual : AddOverflow.lane x y old=some (w,t)) :
    t.testBit 2 = (old.testBit 2 || decide (overflowMidpoint≤|sum x y|)) := by
  obtain ⟨small,v,ix,ok,_,_⟩|⟨big,ok⟩ := classified a b old
  · have eq := congrArg Prod.snd (Option.some.inj (actual.symm.trans ok))
    change t=(if ix then old ||| 16 else old) at eq
    rw [eq]
    cases ix <;> simp [not_le_of_gt small,Nat.testBit_or,show Nat.testBit 16 2=false from rfl]
  · have eq := congrArg Prod.snd (Option.some.inj (actual.symm.trans ok))
    change t=(old ||| 4) ||| 16 at eq
    simp [eq,big,Nat.testBit_or,show Nat.testBit 4 2=true from rfl]

theorem scalar_status {raw d n m s t} (dec : OriginalClosure.Scalar.Raw.decode (some raw)=some (.add,d,n,m))
    (al : (s : Strict.State).pc.toNat%4=0) (a : Normal s.v[n]!) (b : Normal s.v[m]!)
    (actual : AddOverflow.scalarStep raw s=some t) :
    t.fpsr.testBit 2 = (s.fpsr.testBit 2 || decide (overflowMidpoint≤|sum s.v[n]! s.v[m]!|)) := by
  obtain ⟨w,q,ok⟩ := total a b s.fpsr
  have eq := Option.some.inj (actual.symm.trans (scalar_result s dec al ok))
  rw [eq]; exact status_observer a b ok

theorem vector_status {raw d n m s t} (dec : OriginalClosure.Vector.resolve .add raw=some (d,n,m,2))
    (al : (s : FFTCore.S).pc.toNat%4=0) (a : Normal s.lo[n]!) (b : Normal s.lo[m]!)
    (c : Normal s.hi[n]!) (e : Normal s.hi[m]!) (actual : AddOverflow.vectorStep raw s=some t) :
    t.fpsr.testBit 2 = (s.fpsr.testBit 2 || decide (overflowMidpoint≤|sum s.lo[n]! s.lo[m]!|) ||
      decide (overflowMidpoint≤|sum s.hi[n]! s.hi[m]!|)) := by
  obtain ⟨lo,q,l⟩ := total a b s.fpsr
  obtain ⟨hi,r,h⟩ := total c e q
  have eq := Option.some.inj (actual.symm.trans (vector_result s dec al l h))
  rw [eq]
  change r.testBit 2=_
  rw [status_observer c e h,status_observer a b l]

end AddOverflow
