import Visible
import ExtraStep

namespace RoundEight
open Arm64 FreshTransfer FreshA64.Application
open RoundSeven

/-- On this exact program's authenticated paths the original constant-time comparison is
    exactly equality of complete event lists. -/
theorem ct_equiv_iff {p s t tr q a b es} (left : Auth p s t tr) (right : Auth q a b es) :
    ctTraceEquiv tr es ↔ tr=es := by
  simpa [ctTraceEquiv,ct_original left,ct_original right] using (eq_comm : es=tr ↔ tr=es)

def ditCaller (dit : Bool) : State := { RoundSix.Control.caller with dit := dit }

private theorem caller_entry (d : Bool) : Entry (project (ditCaller d)) := RoundSix.Control.entry
private theorem caller_grants (d : Bool) : Grants (ditCaller d).mem := RoundSix.Control.grants

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

private abbrev p : Program := default
private def afterFirst (d : Bool) := execInstPure (dmInstr 0) (ditCaller d)
private theorem fetched (d : Bool) :
    p.fetchMem (ditCaller d).mem (ditCaller d).pc=some (dmInstr 0) := by cases d <;> decide +kernel

private theorem next_state {d t} (h : Step p (ditCaller d) t) : t=afterFirst d := by
  have read := fetched d
  cases h with
  | exec _ hf _ => rw [read] at hf; cases hf; rfl
  | exec_svc _ hf _ => rw [read] at hf; contradiction
  | halt_unmapped _ hf => rw [read] at hf; contradiction

private theorem starts {s f tr} (h : RoundSix.First p s f tr) (off : s.pc≠stop.toBitVec) :
    ∃ tail, tr=.pc s.pc::tail := by
  cases h with
  | here _ hit => exact (off hit).elim
  | next =>
    unfold stepEffects
    split <;> exact ⟨_,rfl⟩

private theorem first_events {d f tr} (h : RoundSix.First p (ditCaller d) f tr) :
    ∃ tail, tr=stepEffects p (ditCaller d) (afterFirst d) ++ .pc (afterFirst d).pc::tail := by
  cases h with
  | here _ hit => exact (by decide : 0x400000#64≠stop.toBitVec) hit |>.elim
  | next _ e left =>
    obtain rfl := next_state e
    have away : (afterFirst d).pc≠stop.toBitVec := by cases d <;> decide +kernel
    obtain ⟨tail,tailEq⟩ := starts left away
    exact ⟨tail,by rw [tailEq]⟩

private theorem data_on : stepEffects p (ditCaller true) (afterFirst true)=[.pc 0x400000] := by decide +kernel
private theorem data_off : stepEffects p (ditCaller false) (afterFirst false)=[.pc 0x400000,.nonDit [0,3273]] := by decide +kernel

/-- Changing DIT between two admitted starts changes the original observation, even though
    every mathematical receipt pair occurs on both unique first returns. -/
theorem admitted_callers_differ :
    ∃ f tr g es, RoundSix.First (default : Program) (ditCaller true) f tr ∧
      RoundSix.First (default : Program) (ditCaller false) g es ∧
      (∀ item ∈ receipt, item ∈ index tr ∧ item ∈ index es) ∧ ¬ctTraceEquiv tr es := by
  obtain ⟨f,tr,first,_,_,_,_,pairs⟩ := visible_receipt p (ditCaller true) (caller_entry _) rfl (caller_grants _)
  obtain ⟨g,es,other,_,_,_,_,pairs'⟩ := visible_receipt p (ditCaller false) (caller_entry _) rfl (caller_grants _)
  have aut := authenticated_first p _ (caller_entry _) rfl (caller_grants _) first
  have aut' := authenticated_first p _ (caller_entry _) rfl (caller_grants _) other
  refine ⟨f,tr,g,es,first,other,fun item mem => ⟨pairs item mem,pairs' item mem⟩,?_⟩
  rw [ct_equiv_iff aut aut']
  obtain ⟨tail,tt⟩ := first_events first
  obtain ⟨rest,ee⟩ := first_events other
  rw [tt,ee,data_on,data_off]
  simp

#print axioms admitted_callers_differ
end RoundEight
