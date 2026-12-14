import OriginalClosure.FloatingCensus
import OriginalClosure.NormalVectorMachine
import OriginalClosure.TinyPhysical

namespace OriginalClosure.FloatingAbsence
open HOLBridge HOLBridge.Physical
open HOLBridge.FamilyMemory (bytesAt)
open FreshFP SemanticFP

set_option maxRecDepth 131072
set_option maxHeartbeats 6000000

private theorem lift_step {s t : Strict.State} (choice : Bool) (valid : Nu.nuValid s)
    (old : Nu.nuStep s=some t) : NormalAddMachine.step choice s=some t := by
  apply NormalAddMachine.preserves
  rw [ImmediateFloat.extended]
  apply TinyWorkload.keep_nu
  rwa [Scalar.Raw.nu_eq,FPControl.Raw.same,FPControl.valid_step _ _ valid]

private def afterPage : Strict.State :=
  {Strict.nuStart with pc:=0x400004, x:=Strict.nuStart.x.set! 8 0x420000}

private def afterMove : Strict.State :=
  {afterPage with pc:=0x400008, v:=afterPage.v.set! 2 0x3ff0000000000000}

/-- The first two instructions of the actual strict ν numerical entry. -/
theorem strict_prefix (first second : Bool) :
    ∃ s t, NormalAddMachine.step first Strict.nuStart=some s ∧ s.pc=0x400004 ∧
      Scalar.wordAt strictNu ((s.pc-strictNu.textBase).toNat/4)=some 0x1e6e1002 ∧
      NormalAddMachine.step second s=some t ∧ t.pc=0x400008 ∧ t.v[2]! = 0x3ff0000000000000 :=
  by
    refine ⟨afterPage,afterMove,lift_step first ?_ ?_,rfl,by decide +kernel,lift_step second ?_ ?_,rfl,by decide +kernel⟩
    · unfold Nu.nuValid; rw [Strict.checkedDecode]; exact ⟨True.intro,True.intro⟩
    · unfold Nu.nuStep; rw [Strict.checkedDecode]; decide +kernel
    · unfold Nu.nuValid; rw [Strict.checkedDecode]; exact ⟨True.intro,True.intro⟩
    · unfold Nu.nuStep; rw [Strict.checkedDecode]; decide +kernel

/-- At the second fetched instruction even the permissive own interpreter reaches
    the next state, while the original s2n relation has no successor at those bytes. -/
theorem strict_separation (first second : Bool) {native : State}
    (sameBytes : bytesAt native.arch 0x1e6e1002) :
    (∃ s t, NormalAddMachine.step first Strict.nuStart=some s ∧ s.pc=0x400004 ∧
      NormalAddMachine.step second s=some t ∧ t.pc=0x400008) ∧ unavailable .immediate native := by
  obtain ⟨s,t,one,pc,_,two,pc',_⟩ := strict_prefix first second
  exact ⟨⟨s,t,one,pc,two,pc'⟩,fetched .immediate sameBytes (by unfold domain; decide +kernel)⟩

theorem vector_separation (choice : Bool) (seed : BitVec 128) {native : State}
    (image : bytesAt native.arch 0x4e62d480) :
    (∃ t, NormalVectorMachine.step choice seed RoundFifteen.vector=some t ∧ t.pc=0x210b38 ∧
      t.lo[0]! = 1 ∧ t.fpsr=0) ∧ unavailable .vectorAdd native := by
  refine ⟨⟨_,NormalVectorMachine.keep choice seed (TinyWorkload.vector_repaired choice seed),rfl,?_,rfl⟩,?_⟩
  · decide +kernel
  · exact fetched .vectorAdd image (by unfold domain; decide +kernel)

end OriginalClosure.FloatingAbsence
