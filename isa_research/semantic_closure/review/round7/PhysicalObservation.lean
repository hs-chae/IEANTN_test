import LCMClosure.TrialCover

namespace RoundSeven
open Arm64 HOLBridge HOLBridge.StatePorts LCMClosure.TrialArithmetic

/-- Decode the CBZ successor from the typed original physical MSUB result for arbitrary
    register operands. Reading X13 includes the zero-divisor semantics of the preceding UDIV. -/
theorem physical_pc (s : Arm64.State) (loc : s.pc=0x400054#64) :
    (afterCB s).pc = if (s.readReg64 (.gpr 12)).toNat ∣ (s.readReg64 (.gpr 11)).toNat
      then 0x400074 else 0x400060 := by
  let u : Physical.State := ⟨dm (afterMS s),[]⟩
  have aligned : (quotientState s).pc.toNat%4=0 := (next_pc s loc).1 ▸ (by decide)
  have original : Physical.sourceStep .sub ⟨dm (quotientState s),[]⟩ u :=
    (Physical.deterministic ..).mpr ⟨aligned,rfl⟩
  have reg : ((dm (afterMS s)).regs 13).toNat =
      (s.readReg64 (.gpr 11)).toNat % (s.readReg64 (.gpr 12)).toNat :=
    (physical_remainder s [] u original).1
  have taken : TestBranch.taken branch (dm (afterMS s))=true ↔
      (s.readReg64 (.gpr 12)).toNat ∣ (s.readReg64 (.gpr 11)).toNat := by
    change (((dm (afterMS s)).regs 13 == 0#64) = true) ↔ _
    rw [beq_iff_eq,←BitVec.toNat_inj,reg,Nat.dvd_iff_mod_eq_zero]
    rfl
  change (if TestBranch.taken branch (dm (afterMS s)) then
      (afterMS s).pc+TestBranch.offset branch else (afterMS s).pc+4) = _
  simp only [taken,(next_pc s loc).2]
  rfl

end RoundSeven
