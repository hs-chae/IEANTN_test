import OriginalClosure.StrictFlagHistory
import RawPhysical
import RawInvalid
import RawInexact
import NaNCount

namespace OriginalClosure.RawAddWorkloads
open FreshFP SemanticFP FFTCore
set_option maxRecDepth 131072

theorem scalar_payload (choice : Bool) (fpsr : Nat) :
    let s := RawAdd.scalarFixture fpsr
    scalar choice s=some {s with pc:=0x400028,v:=s.v.set! 0 RawAdd.propagated,fpsr:=fpsr ||| 1} := by
  have witness := RawAdd.scalar_site fpsr
  dsimp only
  rw [scalar_action choice (RawAdd.scalarFixture fpsr) witness.1 (by decide +kernel :
    Scalar.Raw.decode (some 0x1e602840)=some (.add,0,2,0))]
  exact witness.2

theorem vector_payload (choice : Bool) (seed : BitVec 128) (fpsr : Nat) :
    let s := RawAdd.vectorFixture fpsr
    vector choice seed s=some {vw {s with pc:=0x210b38} 0 2 RawAdd.propagated with fpsr:=fpsr ||| 1} := by
  obtain ⟨image,result⟩ := RawAdd.vector_site fpsr
  dsimp only
  simp only [vector,show NormalVectorMachine.fetch (RawAdd.vectorFixture fpsr)=some NormalVectorMachine.raw from image,ite_true]
  exact result

theorem scalar_invalid {w d n m} (s t : Strict.State) (choice : Bool)
    (image : Scalar.wordAt strictNu ((s.pc-strictNu.textBase).toNat/4)=some w)
    (op : Scalar.Raw.decode (some w)=some (.add,d,n,m)) (al : s.pc.toNat%4=0) (done : scalar choice s=some t) :
    ∃ bits flags, RawAdd.lane s.v[n]! s.v[m]! s.fpsr=some (bits,flags) ∧ t.fpsr=flags ∧
      flags.testBit 0=(s.fpsr.testBit 0 || RawAdd.invalid (UnpackSource.unpack s.v[n]! false) (UnpackSource.unpack s.v[m]! false)) := by
  obtain ⟨bits,mask,_,lane⟩ := RawAdd.raw_total s.v[n]! s.v[m]! s.fpsr
  rw [scalar_action choice s image op] at done
  have state := Option.some.inj (done.symm.trans (RawAdd.scalar_result s op al lane))
  exact ⟨bits,_,lane,congrArg Strict.State.fpsr state,RawAdd.invalid_observer lane⟩

end OriginalClosure.RawAddWorkloads
