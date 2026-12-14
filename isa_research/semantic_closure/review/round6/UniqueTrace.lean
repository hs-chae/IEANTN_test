import LCMClosure.DivisionCover

namespace RoundSix
open Arm64 FreshTransfer LCMClosure.DivisionTrace

/-- The original one-step relation with effect accumulation and a first-stop guard. -/
inductive First (p : Program) : State → State → List Effect → Prop where
  | here (s : State) (atStop : s.pc = FreshA64.Application.stop.toBitVec) : First p s s []
  | next {s t f tr} (live : s.pc ≠ FreshA64.Application.stop.toBitVec)
      (edge : Step p s t) (rest : First p t f tr) : First p s f (stepEffects p s t ++ tr)

theorem First.trace {p s t tr} (f : First p s t tr) : StepsTrace p s t tr := by
  induction f with
  | here => exact .refl _
  | next _ edge _ ih => exact .step edge ih

theorem first_forced {p s t tr} (path : Before p s t tr)
    (hit : t.pc = FreshA64.Application.stop.toBitVec) :
    First p s t tr ∧ ∀ f es, First p s f es → f=t ∧ es=tr := by
  induction path with
  | refl =>
    refine ⟨.here _ hit,?_⟩
    intro f es other
    cases other with
    | here => exact ⟨rfl,rfl⟩
    | next live => exact (live hit).elim
  | next live unique rest ih =>
    obtain ⟨walk,only⟩ := ih hit
    refine ⟨.next live ((unique _).mpr rfl) walk,?_⟩
    intro f es other
    cases other with
    | here _ done => exact (live done).elim
    | next _ edge tail =>
      obtain rfl := (unique _).mp edge
      obtain ⟨rfl,rfl⟩ := only _ _ tail
      exact ⟨rfl,rfl⟩

private theorem of_until {p : Program} {s f : State}
    (st : StepsUntil p (fun q => q.pc=FreshA64.Application.stop.toBitVec) s f) (atStop : f.pc=FreshA64.Application.stop.toBitVec) :
    ∃ es, First p s f es := by
  induction st with
  | refl _ => exact ⟨[],.here _ atStop⟩
  | step live edge _ ih => obtain ⟨es,rest⟩ := ih atStop; exact ⟨_,.next live edge rest⟩

theorem canonical (p : Program) (s : State) (entry : FreshA64.Application.Entry (project s))
    (running : s.status=.Running) (grants : Grants s.mem) :
    ∃ f tr, First p s f tr ∧ OriginalOutput s f ∧ ∀ t es, First p s t es → t=f ∧ es=tr := by
  obtain ⟨final,ret⟩ := FreshA64.Application.machine_returns (project s) entry
  obtain ⟨f,tr,forced,proj,_,_,_⟩ := trace_prefix p ret.path entry.2.1 s rfl running grants
  have hit : f.pc=FreshA64.Application.stop.toBitVec := congrArg UInt64.toBitVec ((congrArg FreshA64.State.pc proj).trans ret.pc)
  obtain ⟨one,all⟩ := first_forced forced hit
  obtain ⟨⟨original,steps,output,_,_⟩,_⟩ := original_machine_returns p s entry running grants
  obtain ⟨es,first⟩ := of_until steps output.1
  exact ⟨f,tr,one,(all original es first).1 ▸ output,all⟩

#print axioms canonical
end RoundSix
