import OriginalClosure.Return

namespace RoundFour.RET
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind OriginalClosure.Return

/-- RET XZR (0xd65f03e0) at address zero. Its zero target makes every
    successful original step a self-loop on the DeepMind machine state. -/
private def entry (d : Bool) : State where
  os := {}
  dit := d
  mem := Mem.ofFn (fun a => if a=0 then 0xe0 else if a=1 then 3 else if a=2 then 0x5f
                           else if a=3 then 0xd6 else 0)
           (fun _ => some Perm.rx)

private theorem image_ok (d : Bool) : instructionAt (dm (entry d)) (regBranchWord 2 31) := by
  cases d <;> rfl

private theorem original_step (p : Program) (d : Bool) : Step p (entry d) (entry d) :=
  (full p _ _ 31 (image_ok d)).mpr ⟨rfl,by cases d <;> rfl⟩

private theorem effects (p : Program) (d : Bool) :
    stepEffects p (entry d) (entry d) =
      if d then [.pc 0] else [.pc 0,.nonDit [0]] := by
  rw [regBranchTrace p _ _ 2 31 ((image _ _).mp (image_ok d))]
  cases d <;> rfl

def effectsAt (d : Bool) : Nat → List Effect
  | 0 => []
  | n+1 => if d then .pc 0 :: effectsAt d n else .pc 0 :: .nonDit [0] :: effectsAt d n

theorem original_trace (p : Program) (d : Bool) (n : Nat) :
    StepsTrace p (entry d) (entry d) (effectsAt d n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    have h := StepsTrace.step (original_step p d) ih
    rw [effects] at h
    cases d <;> exact h

theorem constant_time (d : Bool) (n : Nat) : ctTrace? (effectsAt d n) = some (effectsAt d n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases d <;> unfold ctTrace? at ih ⊢ <;> simp [effectsAt,ctEffect?,List.mapM_cons,ih]

theorem trace_lengths (d : Bool) (n : Nat) : (effectsAt d n).length = if d then n else 2*n := by
  induction n with
  | zero => cases d <;> rfl
  | succ n ih => cases d <;> simp_all [effectsAt,Nat.mul_succ]

theorem distinguished_at_every_positive_length (p : Program) {n : Nat} (hn : n > 0) :
    dm (entry false) = dm (entry true) ∧
    StepsTrace p (entry false) (entry false) (effectsAt false n) ∧
    StepsTrace p (entry true) (entry true) (effectsAt true n) ∧
    ¬ ctTraceEquiv (effectsAt false n) (effectsAt true n) := by
  refine ⟨rfl,original_trace p false n,original_trace p true n,?_⟩
  rintro ⟨t,u,v⟩
  rw [constant_time] at u v
  have eq := congrArg List.length (Option.some.inj (u.trans v.symm))
  rw [trace_lengths,trace_lengths] at eq
  simp at eq
  omega

#print axioms distinguished_at_every_positive_length
end RoundFour.RET
