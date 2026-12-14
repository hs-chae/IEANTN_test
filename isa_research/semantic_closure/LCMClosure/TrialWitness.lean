import PhysicalTransfer
import LCMClosure.TrialSegment

namespace LCMClosure.TrialArithmetic
open Arm64 FreshTransfer HOLBridge HOLBridge.StatePorts
open FreshA64.Application (expected)
open LCMClosure.DivisionTrace
open HOLBridge.DirectBranch (History)
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

def Retired (p : Program) (s f : Arm64.State) (tr : List Effect) (h : History H) (n d : Nat) : Prop :=
  ∃ a pre tail, Before p s a pre ∧ RoundSix.AtTrial a n d ∧ Nonempty (Slice p a h) ∧
    (afterCB a).pc=0x400060#64 ∧
    StepsTrace p (afterCB a) f tail ∧
    tr=pre++stepEffects p a (quotientState a)++stepEffects p (quotientState a) (afterMS a)++
      stepEffects p (afterMS a) (afterCB a)++tail

theorem value_operands {s : Arm64.State} {n d : Nat} (a : RoundSix.AtTrial s n d)
    (nn : n<2^64) (dd : d<2^64) :
    (s.readReg64 (.gpr 11)).toNat=n ∧ (s.readReg64 (.gpr 12)).toNat=d :=
  ⟨(congrArg BitVec.toNat a.numerator).trans (Nat.mod_eq_of_lt nn),
   (congrArg BitVec.toNat a.denominator).trans (Nat.mod_eq_of_lt dd)⟩

/-- Instantiate the typed denotation of the exact original HOL MSUB term.
    The result and the complete native history are recovered from this outcome. -/
theorem physical_remainder (s : Arm64.State) (h : Physical.History) (u : Physical.State)
    (step : Physical.sourceStep .sub ⟨dm (quotientState s),h⟩ u) :
    (u.arch.regs 13).toNat=(s.readReg64 (.gpr 11)).toNat%(s.readReg64 (.gpr 12)).toNat ∧
      u.arch=dm (afterMS s) ∧ u.history=h := by
  obtain ⟨_,rfl⟩ := (Physical.deterministic .sub (quotientState s) h u).mp step
  exact ⟨remainder s,rfl,rfl⟩

theorem nonzero_at_fallthrough (s : Arm64.State) (loc : s.pc=0x400054#64)
    (fall : (afterCB s).pc=0x400060#64) : (dm (afterMS s)).regs 13 ≠ 0 := by
  intro zero
  have take : TestBranch.taken branch (dm (afterMS s))=true := beq_iff_eq.mpr zero
  change (if TestBranch.taken branch (dm (afterMS s)) then
    (afterMS s).pc+TestBranch.offset branch else (afterMS s).pc+4)=0x400060#64 at fall
  rw [if_pos take, (next_pc s loc).2] at fall
  contradiction

/-- Reading X13 in the reified native result supplies the number whose zero test
    controls the observed branch, for every aligned admitted visit. -/
theorem retired_nonfactor {s f : Arm64.State} {p : Program} {tr : List Effect} {h : History H} {n d : Nat}
    (visit : Retired p s f tr h n d) (nn : n<2^64) (dd : d<2^64) :
    ¬ d ∣ n := by
  obtain ⟨a,_,_,_,atSite,_,pc,_,_⟩ := visit
  obtain ⟨x,y⟩ := value_operands atSite nn dd
  have al : (quotientState a).pc.toNat%4=0 := (next_pc _ atSite.pc).1 ▸ (by decide)
  let u : Physical.State := ⟨dm (afterMS a),[]⟩
  have native : Physical.sourceStep .sub ⟨dm (quotientState a),[]⟩ u :=
    (Physical.deterministic ..).mpr ⟨al,rfl⟩
  obtain ⟨value,arch,_⟩ := physical_remainder a [] u native
  rw [x,y] at value
  intro divides
  rw [Nat.mod_eq_zero_of_dvd divides] at value
  have zero : u.arch.regs 13=0 := BitVec.eq_of_toNat_eq value
  exact nonzero_at_fallthrough a atSite.pc pc (arch ▸ zero)

theorem same_trace (p : Program) (s : Arm64.State) (h : History H)
    (entry : FreshA64.Application.Entry (project s)) (running : s.status=.Running) (grants : Grants s.mem) :
    ∃ f tr, RoundSix.First p s f tr ∧ OriginalOutput s f ∧
      (∀ t es, RoundSix.First p s t es → t=f ∧ es=tr) ∧
      ∀ (i : Fin expected.length) (j : Nat), 2≤j → j*j≤expected[i.val] →
        Retired p s f tr h expected[i.val] j := by
  obtain ⟨f,tr,first,out,only,ev⟩ := RoundSix.trial_events p s entry running grants
  refine ⟨f,tr,first,out,only,?_⟩
  intro i j two sq
  obtain ⟨a,b,pre,tail,earlier,edge,walk,atSite,divEffects,shape,nonzero⟩ := ev i j two sq
  have seg := slice p a h atSite
  obtain rfl := (seg.divide b).mp edge
  have nn : expected[i.val]<2^64 := (RoundSix.checked_trial i).2.1 ▸ expected[i.val].toUInt64.toNat_lt
  have dd : j<2^64 := by nlinarith
  obtain ⟨x,y⟩ := value_operands atSite nn dd
  have nondiv := mt (Nat.dvd_iff_mod_eq_zero.mp) nonzero
  have pc := branch_target a atSite.pc
  change (afterCB a).pc=_ at pc
  rw [x,y,if_neg nondiv] at pc
  obtain ⟨bl,cl⟩ := next_pc a atSite.pc
  cases walk with
  | refl => exact (by decide : 0x400058#64≠FreshA64.Application.stop.toBitVec) (bl.symm.trans out.1) |>.elim
  | @step _ c _ tail step next =>
    obtain rfl := (seg.subtract c).mp step
    cases next with
    | refl => exact (by decide : 0x40005c#64≠FreshA64.Application.stop.toBitVec) (cl.symm.trans out.1) |>.elim
    | @step _ v _ rest edge trail =>
      obtain rfl := (seg.jump v).mp edge
      refine ⟨a,pre,rest,earlier,atSite,⟨seg⟩,pc,trail,?_⟩
      simpa only [divEffects,List.append_assoc] using shape

end LCMClosure.TrialArithmetic
