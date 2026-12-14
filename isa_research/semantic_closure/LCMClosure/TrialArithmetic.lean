import LCMClosure.DivisionMachine
import MultiplySites
import TestBranchSimulation

namespace LCMClosure.TrialArithmetic
open Arm64 FreshTransfer HOLBridge HOLBridge.StatePorts
open HOLBridge.Multiply

def divWord := UnsignedDivision.word 11 12 13
def quotientState (s : Arm64.State) := Division.result s divWord false
def subtractState (s : Arm64.State) := Multiply.doneState s (PrimeCover.kind .sub)
  (PrimeCover.rn .sub) (PrimeCover.rm .sub) (PrimeCover.rd .sub) (PrimeCover.ra .sub)
def branch : TestBranch.Form := .compare true false 6 13

theorem quotient_state (s : Arm64.State) : quotientState s =
    (s.writeReg64 (.gpr 13) (if s.readReg64 (.gpr 12)=0 then 0 else
      s.readReg64 (.gpr 11) / s.readReg64 (.gpr 12))).advancePC := by
  unfold quotientState Division.result divWord
  obtain ⟨_,_,hi,n,m,d⟩ := UnsignedDivision.original_fields 11 12 13
  rw [hi,n,m,d]
  rfl

theorem unchanged_image (s : Arm64.State) :
    (quotientState s).mem=s.mem ∧ (subtractState (quotientState s)).mem=s.mem ∧
    (quotientState s).status=s.status ∧ (subtractState (quotientState s)).status=s.status :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- The integer quotient instruction preserves the entire memory. Keep actual
    bytes and effective one-byte permissions when forgetting Linux-private state. -/
def integerView (s : Arm64.State) : BinaryLCM.Cpu where
  pc := s.pc
  regs := s.regs
  sp := s.sp
  pstate := s.pstate
  vregs := s.vregs
  fpsr := s.fpsr
  tpidrEl0 := s.tpidrEl0
  dit := s.dit
  exclFails := s.exclFails
  status := s.status
  mem := Mem.ofFn s.mem.read8 (fun a => (s.mem.perm a).map fun m =>
    { m with r := s.mem.canRead a 1 })
  os := ()

theorem source_quotient (s : Arm64.State) : (quotientState s).readReg64 (.gpr 13)=
    if s.readReg64 (.gpr 12)=0 then 0 else s.readReg64 (.gpr 11)/s.readReg64 (.gpr 12) := by
  let core := integerView s
  have both := (UnsignedDivision.produced core 11 12 13).symm.trans
    (UnsignedDivision.source_value 11 12 13 (BinaryLCM.Reference.project core))
  have reg := congrArg (fun t : BinaryLCM.Reference.State => t.readX 13) (Option.some.inj both)
  change (quotientState s).readReg64 (.gpr 13)=(if s.readReg64 (.gpr 12) == 0 then 0 else
    s.readReg64 (.gpr 11)/s.readReg64 (.gpr 12)) at reg
  simpa only [beq_iff_eq] using reg

theorem remainder (s : Arm64.State) : ((dm (subtractState (quotientState s))).regs 13).toNat =
    (s.readReg64 (.gpr 11)).toNat % (s.readReg64 (.gpr 12)).toNat := by
  let b := quotientState s
  have x : ((dm b).regs 11).toNat=(s.readReg64 (.gpr 11)).toNat := rfl
  have y : ((dm b).regs 12).toNat=(s.readReg64 (.gpr 12)).toNat := rfl
  have q : ((dm b).regs 13).toNat=((dm b).regs 11).toNat/((dm b).regs 12).toNat := by
    rw [x,y]
    change (b.readReg64 (.gpr 13)).toNat=_
    dsimp only [b]
    rw [source_quotient]
    change (if s.readReg64 (.gpr 12)=0 then 0#64 else
      s.readReg64 (.gpr 11)/s.readReg64 (.gpr 12)).toNat=_
    split
    · rename_i zero
      rw [zero]
      simp
    · rfl
  exact (PrimeCover.destination b .sub).trans ((PrimeCover.trial_remainder (dm b) q).trans (by rw [x,y]))

theorem next_pc (s : Arm64.State) (loc : s.pc=0x400054#64) :
    (quotientState s).pc=0x400058#64 ∧ (subtractState (quotientState s)).pc=0x40005c#64 := by
  change s.pc+4=0x400058#64 ∧ s.pc+4+4=0x40005c#64
  rw [loc]
  decide

theorem branch_taken (s : Arm64.State) :
    TestBranch.taken branch (dm (subtractState (quotientState s)))=true ↔
    (s.readReg64 (.gpr 12)).toNat ∣ (s.readReg64 (.gpr 11)).toNat := by
  change ((dm (subtractState (quotientState s))).regs 13 == 0#64)=true ↔ _
  rw [beq_iff_eq,←BitVec.toNat_inj,remainder,Nat.dvd_iff_mod_eq_zero]
  rfl

theorem branch_target (s : Arm64.State) (loc : s.pc=0x400054#64) :
    TestBranch.target branch (dm (subtractState (quotientState s))) =
      if (s.readReg64 (.gpr 12)).toNat ∣ (s.readReg64 (.gpr 11)).toNat then 0x400074 else 0x400060 := by
  unfold TestBranch.target
  have pc := (next_pc s loc).2
  change (dm (subtractState (quotientState s))).pc=0x40005c#64 at pc
  simp only [pc,branch_taken]
  rfl

end LCMClosure.TrialArithmetic
