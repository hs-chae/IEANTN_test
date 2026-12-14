import DivisionReceipt
import EveryPrefix
namespace RoundTwelve
open Arm64 BinaryLCM BinaryLCM.Reference
open LCMClosure RoundEleven RoundEight.SourceReturn

/-- These observations all concern the same valid prefilled caller and the
    same authentic Linux trace. Every source and store-backed memory prefix is
    fixed, while executed quotient states recover the entire operand family. -/
theorem prefilled_trials (p : Program) (native : CpuProgram Unit Unit)
    (a : Reference.State) (valid : ValidEntry a) :
    allTrials.toFinset.card=64190 ∧
    ∃ t f tr, Post AslClosure.tick a t ∧
      RoundSix.First p (linux (reset a t)) f tr ∧ archMem f=t.mem ∧
      (∀ item∈RoundSeven.receipt, item∈RoundSeven.index tr) ∧
      (∀ b, Prefix AslClosure.tick (reset a t) b → b.mem=t.mem) ∧
      (∀ b, Prefix NativeStore.tick (reset a t) b → b.mem=t.mem) ∧
      (∀ i h, PhysicalIssue (reset a t) i h) ∧
      ReachedOn p (linux (reset a t)) tr allTrials := by
  obtain ⟨t,f,tr,post,again,first,mem,receipt,source,nativePrefix,_⟩ :=
    every_issued_store_preserves_memory p native a valid
  obtain ⟨entry,grants⟩ := admitted _ again
  obtain ⟨count,_,_,_,unique,sites⟩ := full_trial_sites p _ entry rfl grants
  obtain ⟨rfl,rfl⟩ := unique _ _ first
  exact ⟨count,t,_,_,post,first,mem,receipt,source,nativePrefix,
    fun i h => PhysicalStoreSite.issued native _ again i h,sites⟩

#print axioms prefilled_trials
end RoundTwelve
