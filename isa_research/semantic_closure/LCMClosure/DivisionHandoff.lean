import LCMClosure.PhysicalDivision
import LCMClosure.TrialWitness

namespace LCMClosure.PhysicalDivision
open Arm64 BinaryLCM HOLBridge HOLBridge.StatePorts HOLBridge.Physical
open FreshTransfer TrialArithmetic
open FreshA64.Application (expected)

/-- At a live trial, the original unavailable transition has an exact
    replacement in the source and independent machine, for all private
    register slots and either independent alignment setting. -/
theorem at_trial (p : Program) (s : Arm64.State) {value divisor : Nat} (atSite : RoundSix.AtTrial s value divisor)
    (history : Physical.History) (x : FreshA64.State) (obs : ArchitecturalEq (project s) x) (align : Bool) :
    (∀ R, interpret xudiv R → ∀ t, ¬ R ⟨dm s,history⟩ t) ∧
    (∀ t, Step p s t ↔ t=quotientState s) ∧
    (∃ y, FreshA64.stepIn (translatedMap s.mem align) x=some y ∧ ArchitecturalEq (project (quotientState s)) y) ∧
    UnsignedDivision.source 11 12 13 (Reference.project (TrialArithmetic.integerView s)) =
      some (Reference.project (Division.result (TrialArithmetic.integerView s) divWord false)) := by
  have loc : s.pc=(FreshTransfer.site 21).toBitVec := atSite.pc
  have fetch := atSite.grants.code 21
  rw [←loc] at fetch
  have al : s.pc.toNat%4=0 := by rw [atSite.pc]; decide
  have range : s.pc.toNat+4 ≤ 2^48 := by rw [atSite.pc]; decide
  have good : CheckedDivision.FetchOK s := ⟨al,range,fetch⟩
  obtain ⟨dmStep,own,agree⟩ := CheckedDivision.full p s x obs align 11 12 13 atSite.word
  refine ⟨fun R proof t => (exact_original R).mp proof 11 12 13 _ t ((FamilyMemory.fetched_bytes ..).mp atSite.word),
          fun t => ?_,⟨_,own.trans (ite_eq_left good),agree⟩,UnsignedDivision.produced ..⟩
  simpa [al,fetch,atSite.running,quotientState,divWord] using dmStep t

/-- The missing source transition and both successful replacements occur at
    every trial required by every output on the same authentic first return. -/
theorem each_trial (p : Program) (s : Arm64.State) (entry : FreshA64.Application.Entry (project s))
    (run : s.status=.Running) (grants : Grants s.mem) :
    ∃ f tr, RoundSix.First p s f tr ∧ (∀ u es, RoundSix.First p s u es → u=f ∧ es=tr) ∧
      ∀ (i : Fin expected.length) (j : Nat), 2≤j → j*j≤expected[i.val] →
        ∃ a pre tail, DivisionTrace.Before p s a pre ∧ RoundSix.AtTrial a expected[i.val] j ∧
          tr=pre++stepEffects p a (quotientState a)++tail ∧
          (∀ h R, interpret xudiv R → ∀ t, ¬R (⟨dm a,h⟩ : Physical.State) t) ∧
          (∀ u, Step p a u ↔ u=quotientState a) ∧
          ∀ x, ArchitecturalEq (project a) x → ∀ align, ∃ y,
            FreshA64.stepIn (translatedMap a.mem align) x=some y ∧ ArchitecturalEq (project (quotientState a)) y := by
  obtain ⟨f,tr,first,_,unique,visits⟩ := same_trace p s ([] : DirectBranch.History Unit) entry run grants
  refine ⟨f,tr,first,unique,?_⟩
  intro i j lo hi
  obtain ⟨a,pre,tail,before,trial,_,_,_,shape⟩ := visits i j lo hi
  refine ⟨a,pre,stepEffects p (quotientState a) (afterMS a) ++ stepEffects p (afterMS a) (afterCB a) ++ tail,before,trial,?_,?_,?_,?_⟩
  · simpa only [List.append_assoc] using shape
  · intro h
    exact (at_trial p a trial h (project a) (ArchitecturalEq.refl _) false).1
  · exact (at_trial p a trial [] (project a) (ArchitecturalEq.refl _) false).2.1
  · intro x obs align
    exact (at_trial p a trial [] x obs align).2.2.1

end LCMClosure.PhysicalDivision
