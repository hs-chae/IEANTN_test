import LCMClosure.Permissions
import Lean

namespace LCMClosure.ArchitecturalEq
open FreshA64
set_option maxHeartbeats 2000000
local macro "fieldOf" : term => return Lean.mkIdent ((Lean.Name.num `_private.ISAIndependent.Decode 0) ++ `FreshA64.fld)

private def NamedReads (o : Option Instr) := ∀ i, o=some i → ∀ k ∈ readRegs i, k<32

private theorem named_if {p : Prop} [Decidable p] {a b : Option Instr}
    (ha : NamedReads a) (hb : NamedReads b) : NamedReads (if p then a else b) := by
  split <;> assumption

theorem decoded_reads {w : UInt32} {i : Instr} (raw : decode w=some i) :
    ∀ k ∈ readRegs i, k<32 := by
  have field (lo : Nat) : fieldOf w lo 5 < 32 := by
    change ((w >>> lo.toUInt32).toNat &&& 31) < 32
    exact Nat.lt_succ_of_le Nat.and_le_right
  have named : NamedReads (decode w) := by
    unfold decode
    repeat' apply named_if
    all_goals intro op h k hk
    all_goals cases h
    all_goals simp only [readRegs,List.mem_cons,List.not_mem_nil,or_false] at hk
    all_goals have h0 := field 0
    all_goals have h5 := field 5
    all_goals have h10 := field 10
    all_goals have h16 := field 16
    all_goals omega
  exact named i raw

theorem effects {x y : State} (obs : ArchitecturalEq x y) (i : Instr) (inputs : ∀ k ∈ readRegs i, k<32) :
    eval i x.pc x.regs x.sp x.flags = eval i y.pc y.regs y.sp y.flags := by
  rw [obs.pc,obs.nzcv]
  apply eval_congr_regs
  · intro k hk nz
    have lk := inputs k hk
    exact obs.xregs ⟨k,by omega⟩
  · exact fun _ => obs.sp

theorem apply_effect {x y : State} (obs : ArchitecturalEq x y) (e : Effect) :
    ArchitecturalEq (applyEffect e x) (applyEffect e y) := by
  refine ⟨rfl,?_,rfl,?_,obs.qregs,?_⟩
  · exact congrArg (Option.getD e.spWrite) obs.sp
  · intro k
    cases h : e.regWrite with
    | none => simpa [applyEffect,h] using obs.xregs k
    | some z =>
      obtain ⟨d,v⟩ := z
      simp only [applyEffect,h,writeReg]
      split <;> first | rfl | exact obs.xregs k
  · simp only [applyEffect,obs.bytes]

theorem executed {x y : State} (obs : ArchitecturalEq x y) {w : UInt32} {i : Instr}
    (raw : decode w=some i) : ArchitecturalEq (exec i x) (exec i y) := by
  unfold exec
  rw [effects obs i (decoded_reads raw)]
  exact apply_effect obs _

/-- Both complete checked successor sets on arbitrary memory and permission maps. -/
theorem step {x y : State} (obs : ArchitecturalEq x y) (map : FlatMap) :
    Option.Rel ArchitecturalEq (stepIn map x) (stepIn map y) := by
  unfold stepIn
  rw [obs.pc,obs.bytes]
  split
  · exact .none
  · cases raw : decode (fetch y.mem y.pc) with
    | none => exact .none
    | some i =>
      have act := effects obs i (decoded_reads raw)
      rw [obs.pc] at act
      dsimp only [Bind.bind,Option.bind]
      rw [act]
      split
      · exact .some (apply_effect obs _)
      · exact .none

/-- The same architectural classes give the same finite return observation at
    every fuel and stop PC; no workload or entry restriction is needed. -/
theorem run {x y : State} (obs : ArchitecturalEq x y) (map : FlatMap) (stop : Word) (fuel : Nat) :
    Option.Rel ArchitecturalEq (runToIn map stop fuel x) (runToIn map stop fuel y) := by
  induction fuel generalizing x y with
  | zero =>
    simp only [runToIn,obs.pc]
    split <;> first | exact .none | exact .some obs
  | succ n ih =>
    simp only [runToIn,obs.pc]
    split
    · exact .some obs
    · have st := step obs map
      generalize stepIn map x=xs at st ⊢
      generalize stepIn map y=ys at st ⊢
      cases st with
      | none => exact .none
      | some h => exact ih h

/-- Natural-number indices above all architectural registers are present in the
    implementation's raw function. They may vary independently at every index. -/
def privateRegs (s : State) (bits : Nat → Bool) : State :=
  {s with regs := fun k => if k<32 then s.regs k else if bits (k-32) then 1 else 0}

theorem private_related (s : State) (bits : Nat → Bool) : ArchitecturalEq s (privateRegs s bits) := by
  refine ⟨rfl,rfl,rfl,?_,fun _ => rfl,rfl⟩
  intro k
  simp [privateRegs,show k.val<32 from by omega]

theorem private_injective (s : State) : Function.Injective (privateRegs s) := by
  intro a b h
  funext k
  have v := congrArg (fun (t : State) => t.regs (k+32)) h
  simp only [privateRegs,show ¬k+32<32 from by omega,↓reduceIte,Nat.add_sub_cancel] at v
  cases ha : a k <;> cases hb : b k <;> simp_all

theorem all_private_runs (s : State) (bits : Nat → Bool) (map : FlatMap) (stop : Word) (fuel : Nat) :
    Option.Rel ArchitecturalEq (runToIn map stop fuel s) (runToIn map stop fuel (privateRegs s bits)) :=
  run (private_related s bits) map stop fuel

end LCMClosure.ArchitecturalEq
