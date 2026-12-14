import LCMClosure.DivisionTrace

namespace LCMClosure.DivisionTrace
open Arm64 BinaryLCM FreshTransfer

/-- The prime for every x can be read directly from one genuine division event
    of the same full execution, with its exact original returned address. -/
theorem cover (p : Program) (s : Arm64.State) (entry : FreshA64.Application.Entry (project s))
    (run : s.status=.Running) (grants : Grants s.mem) :
    ∃ f tr, StepsTrace p s f tr ∧ OriginalOutput s f ∧
      ∀ {x : ℝ}, 3273 ≤ x → x < 89693 →
        ∃ (i : Fin 454) (a b : Arm64.State) (operand : BitVec 64) (pre tail : List Effect),
          Before p s a pre ∧ Step p a b ∧ StepsTrace p b f tail ∧
          tr=pre++[Effect.pc 0x400054,Effect.divOp .W64 false operand 2]++tail ∧
          f.mem.read64 (FreshA64.Application.slot i.val).toBitVec=operand ∧
          Nat.Prime operand.toNat ∧ x < operand.toNat ∧ (operand.toNat : ℝ) < x+x/125 := by
  obtain ⟨f,tr,_,walk,out,each⟩ := at_return p s entry run grants
  refine ⟨f,tr,walk,out,?_⟩
  intro x lo hi
  have returned := out.2.2.1
  obtain ⟨q,member,prime,gap⟩ := ISAConsumer.returned_cover returned lo hi
  rw [returned.buffer] at member
  obtain ⟨j,hj,val⟩ := List.getElem_of_mem member
  let i : Fin 454 := ⟨j,by simpa only [FreshA64.Application.expected_length] using hj⟩
  obtain ⟨a,b,operand,pre,tail,before,edge,last,effects,bytes⟩ := each i
  have equal : operand.toNat=q :=
    (congrArg BitVec.toNat bytes).symm.trans ((out.2.2.2 i).trans ((getElem!_pos FreshA64.Application.expected j hj).trans val))
  exact ⟨i,a,b,operand,pre,tail,before,edge,last,effects,bytes,equal ▸ prime,equal ▸ gap⟩

theorem historical_from_trace (p : Program) (s : Arm64.State) (entry : FreshA64.Application.Entry (project s))
    (run : s.status=.Running) (grants : Grants s.mem) (hd : Dusart2018.v1.proposition_5_4)
    (n : ℕ) (hn : 10712529 ≤ n) : ISAConsumer.HistoricalBound n := by
  obtain ⟨_,_,_,_,events⟩ := cover p s entry run grants
  have complete : BinaryLCM.FiniteCover := by
    intro x lo hi
    obtain ⟨_,_,_,operand,_,_,_,_,_,_,_,prime,lower,upper⟩ := events lo hi
    exact ⟨operand.toNat,prime,lower,upper⟩
  obtain ⟨m,lt,gain⟩ := BinaryLCM.quantitative_of_finite complete hd n hn
  refine ⟨m,?_,lt,gain⟩
  by_contra! hz
  have : m=0 := by omega
  subst m
  simp only [ArithmeticFunction.map_zero,Nat.cast_zero] at gain
  exact (not_lt_of_ge (by positivity)) gain

end LCMClosure.DivisionTrace
