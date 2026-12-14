import RegMemoryPath

namespace HOLBridge.Physical.RegMemory.DataTrace
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.RegisterOffset (baseEvent packed)

/-- LDR XZR, [X0, XZR]. Both register-31 reads use the zero register. -/
def loadDiscard : Fields := ⟨true,true,false,0,31,31⟩

private def bytes (v : BitVec 64) (q : BitVec 64) : BitVec 8 :=
  if q.toNat<4 then FamilyMemory.byte loadDiscard.word q.toNat
  else v.extractLsb' (8*(q.toNat-8)) 8

def entry (seed : Arm64.State) (dit : Bool) (v : BitVec 64) : Arm64.State :=
  let arch : Arch := ⟨0,fun r => if r=0 then 8 else 0,fun _ => 0,0,bytes v⟩
  realize arch {seed with status:=.Running,dit:=dit} (fun _ => some (Perm.rx,{}))

theorem enabled (seed : Arm64.State) (dit : Bool) (v : BitVec 64) : Enabled loadDiscard (entry seed dit v) := by
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,?_,rfl⟩
  intro h
  exact False.elim ((by decide : (0#5)≠31#5) h)

theorem word_value (seed : Arm64.State) (dit : Bool) (v : BitVec 64) :
    packed true (entry seed dit v).mem 8=v := by
  let assembly (x : BitVec 64) :=
    ((((((((0#64 <<< 8 ||| (x.extractLsb' 56 8).zeroExtend 64) <<< 8 |||
      (x.extractLsb' 48 8).zeroExtend 64) <<< 8 ||| (x.extractLsb' 40 8).zeroExtend 64) <<< 8 |||
      (x.extractLsb' 32 8).zeroExtend 64) <<< 8 ||| (x.extractLsb' 24 8).zeroExtend 64) <<< 8 |||
      (x.extractLsb' 16 8).zeroExtend 64) <<< 8 ||| (x.extractLsb' 8 8).zeroExtend 64) <<< 8 |||
      (x.extractLsb' 0 8).zeroExtend 64)
  have bits : ∀ j : Fin 64, (assembly v).getLsbD j.val=v.getLsbD j.val := by
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    repeat' apply And.intro
    all_goals simp +decide only [assembly,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth,BitVec.getLsbD_extractLsb',BitVec.zeroExtend,Fin.val_zero,Fin.val_succ,
      Nat.reduceAdd,Nat.reduceSub,Bool.true_and,Bool.false_and,Bool.not_true,
      Bool.not_false,Bool.false_or,Bool.or_false,decide_true,decide_false]
  exact BitVec.eq_of_getLsbD_eq (fun i hi => bits ⟨i,hi⟩)

/-- The two original trace interfaces disagree about the data of a discarded
    load. All 64 data bits distinguish Linux traces when DIT is disabled. -/
theorem discarded_load (p : Program) (seed : Arm64.State) (dit : Bool) (v : BitVec 64) (h : History) :
    let s := entry seed dit v
    let z := loadDiscard.next s
    (∀ u, Step p s u ↔ u=z) ∧
    (∀ t, rowStep ⟨dm s,h⟩ t ↔ t=⟨dm z,encodeAccess (.load 8 8)::h⟩) ∧
    stepEffects p s z=([.pc 0,.memRead 8 8] ++ (if dit then [] else [.nonDit [v]])) ∧
    StepsTrace p s z ([.pc 0,.memRead 8 8] ++ (if dit then [] else [.nonDit [v]])) := by
  let s := entry seed dit v
  have ok : Admissible [loadDiscard] s := ⟨enabled seed dit v,trivial⟩
  obtain ⟨unique,_⟩ := linux_path p [loadDiscard] s ok
  have steps {α : Type} (r : α → α → Prop) (y z : α) : exactSteps r 1 y z ↔ r y z := by
    change (∃ u, r y u ∧ z=u) ↔ _
    exact ⟨fun ⟨_,st,eq⟩ => eq.symm ▸ st,fun st => ⟨_,st,rfl⟩⟩
  refine ⟨fun u => (steps ..).symm.trans (unique u),fun t => (steps ..).symm.trans (native_path _ s ok h t),?_⟩
  have output := effect_one loadDiscard s ok.1 p
  change stepEffects p s (loadDiscard.next s) = ([.pc 0,.memRead 8 8] ++
    (if dit then [] else [.nonDit [packed true (entry seed dit v).mem 8]])) at output
  rw [word_value seed dit v] at output
  refine ⟨output,?_⟩
  rw [←output]
  have st : Step p s (loadDiscard.next s) := (steps ..).mp ((unique _).mpr rfl)
  simpa only [List.append_nil] using StepsTrace.step st (.refl _)

theorem distinct_values (v w : BitVec 64) :
    ([Effect.pc 0,.memRead 8 8,.nonDit [v]] = [.pc 0,.memRead 8 8,.nonDit [w]]) ↔ v=w := by simp

#print axioms discarded_load
#print axioms distinct_values
end HOLBridge.Physical.RegMemory.DataTrace
