import ASL.WidthAudit
import ASL.PlatformBranch

namespace BinaryLCM.ASL.CoreLanguage
open BinaryLCM.Reference Arm64

def jumpPC (s : State) (t : BitVec 64) : Option State := Platform.branchTo s t .direct

private theorem unpack (f : PState) :
    let v := (Carry.pack f.n f.z f.c f.v).zeroExtend 64
    (⟨v.getLsbD 3,v.getLsbD 2,v.getLsbD 1,v.getLsbD 0⟩ : Flags) = projectFlags f := by
  obtain ⟨n,z,c,v⟩ := f
  cases n <;> cases z <;> cases c <;> cases v <;> rfl

private theorem projected_condition (s : Cpu) (cc : Arm64.CondCode) :
    Arm64.ConditionHolds cc ⟨(project s).flags.n,(project s).flags.z,(project s).flags.c,(project s).flags.v⟩ =
      Arm64.ConditionHolds cc s.pstate := rfl
private theorem projected_pc (s : Cpu) : (project s).pc = s.pc := rfl
private theorem eq31 (s : State) (v : BitVec 64) : s.writeX 31 v = s := rfl

private theorem pack_0 (n z c v : Bool) : (Carry.pack n z c v)[0] = v := by
  cases n <;> cases z <;> cases c <;> cases v <;> rfl
private theorem pack_1 (n z c v : Bool) : (Carry.pack n z c v)[1] = c := by
  cases n <;> cases z <;> cases c <;> cases v <;> rfl
private theorem pack_2 (n z c v : Bool) : (Carry.pack n z c v)[2] = z := by
  cases n <;> cases z <;> cases c <;> cases v <;> rfl
private theorem pack_3 (n z c v : Bool) : (Carry.pack n z c v)[3] = n := by
  cases n <;> cases z <;> cases c <;> cases v <;> rfl
private theorem proj_flags (s : Cpu) : (project s).flags = ⟨s.pstate.n,s.pstate.z,s.pstate.c,s.pstate.v⟩ := rfl
set_option maxRecDepth 60000
set_option linter.unusedSimpArgs false
macro "compare_body" cmd:ident : tactic => `(tactic| (
  simp (config := {decide := true}) [$(Lean.mkIdent cmd.getId):term, Cmd.run, Atom.eval, Expr.eval, Frame.bind, Test.eval, guard, Function.comp_def,
    finish, jumpPC, Platform.branchTo_eq, Platform.readPC_eq, Platform.writeRegister64_eq,
    Platform.writeRegister32_eq, Platform.readRegister64_eq, ShiftZero.run_zero, sourceZeros_eq, sumCall_eq, condCall_eq, Carry.encodeDM, projected_condition, projected_pc, Arm64.CondCode.ofBits, eq31, unpack, pack_0, pack_1, pack_2, pack_3, proj_flags, execInstPure, instruction,
    execAddSubImm, execAddSubShift, execLogicalShift, execMoveWide, evalLogical, evalAddSub,
    Arm64.ConditionHolds, CpuState.readReg, CpuState.writeReg, shiftVal, shift64]
  all_goals first | rfl | (split <;> rename_i h <;> simp_all [proj_flags]) |
    simp [State.writeX,projectFlags]
))

/-- All sites whose operation is interpreted by this register/direct-branch fragment. -/
def usesCore (i : Nat) : Bool :=
  [11,14,15,21,22,25,34,40].contains i == false

private theorem branch_law (s : Cpu) (cc : BitVec 4) (offset : BitVec 64) :
    (Cmd.run jumpPC ⟨project s,fun _ => none,false⟩
      (.branch (.condition cc) (.atom (.branch (.add .pc (.lit offset)))) .skip)).map finish =
    some (project (execInstPure (.bCond (.ofBits cc) offset) s)) := by
  cases h : ConditionHolds (.ofBits cc) s.pstate <;>
    simp [Cmd.run,Test.eval,condCall_eq,projected_condition,h,finish,execInstPure,
      Atom.eval,Expr.eval,jumpPC,Platform.readPC_eq,Platform.branchTo_eq,projected_pc]

private theorem agree_0 (d : Decoded) (hf : d.file = "orr_log_shift.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 0) (project s) = some (project (execInstPure (instruction 0) s)) := by
  rw [site_0 d hf]; compare_body cmd0

private theorem agree_1 (d : Decoded) (hf : d.file = "subs_addsub_shift.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 1) (project s) = some (project (execInstPure (instruction 1) s)) := by
  rw [site_1 d hf]; compare_body cmd1

private theorem agree_2 (d : Decoded) (hf : d.file = "orr_log_shift.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 2) (project s) = some (project (execInstPure (instruction 2) s)) := by
  rw [site_2 d hf]; compare_body cmd2

private theorem agree_3 (d : Decoded) (hf : d.file = "b_cond.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 3) (project s) = some (project (execInstPure (instruction 3) s)) := by
  rw [site_3 d hf]; compare_body cmd3

private theorem agree_4 (d : Decoded) (hf : d.file = "cbz.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 4) (project s) = some (project (execInstPure (instruction 4) s)) := by
  rw [site_4 d hf]; compare_body cmd4

private theorem agree_5 (d : Decoded) (hf : d.file = "orr_log_shift.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 5) (project s) = some (project (execInstPure (instruction 5) s)) := by
  rw [site_5 d hf]; compare_body cmd5

private theorem agree_6 (d : Decoded) (hf : d.file = "add_addsub_imm.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 6) (project s) = some (project (execInstPure (instruction 6) s)) := by
  rw [site_6 d hf]; compare_body cmd6

private theorem agree_7 (d : Decoded) (hf : d.file = "movn.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 7) (project s) = some (project (execInstPure (instruction 7) s)) := by
  rw [site_7 d hf]; compare_body cmd7

private theorem agree_8 (d : Decoded) (hf : d.file = "subs_addsub_imm.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 8) (project s) = some (project (execInstPure (instruction 8) s)) := by
  rw [site_8 d hf]; compare_body cmd8

private theorem agree_9 (d : Decoded) (hf : d.file = "b_cond.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 9) (project s) = some (project (execInstPure (instruction 9) s)) := by
  rw [site_9 d hf]; compare_body cmd9

private theorem agree_10 (d : Decoded) (hf : d.file = "cbz.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 10) (project s) = some (project (execInstPure (instruction 10) s)) := by
  rw [site_10 d hf]; compare_body cmd10

private theorem agree_12 (d : Decoded) (hf : d.file = "subs_addsub_shift.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 12) (project s) = some (project (execInstPure (instruction 12) s)) := by
  rw [site_12 d hf]; compare_body cmd12

private theorem agree_13 (d : Decoded) (hf : d.file = "b_cond.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 13) (project s) = some (project (execInstPure (instruction 13) s)) := by
  rw [site_13 d hf]; compare_body cmd13

private theorem agree_16 (d : Decoded) (hf : d.file = "subs_addsub_shift.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 16) (project s) = some (project (execInstPure (instruction 16) s)) := by
  rw [site_16 d hf]; compare_body cmd16

private theorem agree_17 (d : Decoded) (hf : d.file = "b_cond.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 17) (project s) = some (project (execInstPure (instruction 17) s)) := by
  rw [site_17 d hf]; compare_body cmd17

private theorem agree_18 (d : Decoded) (hf : d.file = "subs_addsub_imm.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 18) (project s) = some (project (execInstPure (instruction 18) s)) := by
  rw [site_18 d hf]; compare_body cmd18

private theorem agree_19 (d : Decoded) (hf : d.file = "b_cond.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 19) (project s) = some (project (execInstPure (instruction 19) s)) := by
  rw [site_19 d hf]; compare_body cmd19

private theorem agree_20 (d : Decoded) (hf : d.file = "movz.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 20) (project s) = some (project (execInstPure (instruction 20) s)) := by
  rw [WidthAudit.site20 d hf,WidthAudit.insertedW_eq]
  rfl

private theorem agree_23 (d : Decoded) (hf : d.file = "cbz.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 23) (project s) = some (project (execInstPure (instruction 23) s)) := by
  rw [site_23 d hf]; compare_body cmd23

private theorem agree_24 (d : Decoded) (hf : d.file = "add_addsub_imm.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 24) (project s) = some (project (execInstPure (instruction 24) s)) := by
  rw [site_24 d hf]; compare_body cmd24

private theorem agree_26 (d : Decoded) (hf : d.file = "subs_addsub_shift.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 26) (project s) = some (project (execInstPure (instruction 26) s)) := by
  rw [site_26 d hf]; compare_body cmd26

private theorem agree_27 (d : Decoded) (hf : d.file = "b_cond.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 27) (project s) = some (project (execInstPure (instruction 27) s)) := by
  rw [site_27 d hf]; exact branch_law s 9 18446744073709551592#64

private theorem agree_28 (d : Decoded) (hf : d.file = "b_uncond.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 28) (project s) = some (project (execInstPure (instruction 28) s)) := by
  rw [site_28 d hf]; compare_body cmd28

private theorem agree_29 (d : Decoded) (hf : d.file = "sub_addsub_imm.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 29) (project s) = some (project (execInstPure (instruction 29) s)) := by
  rw [site_29 d hf]; compare_body cmd29

private theorem agree_30 (d : Decoded) (hf : d.file = "subs_addsub_shift.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 30) (project s) = some (project (execInstPure (instruction 30) s)) := by
  rw [site_30 d hf]; compare_body cmd30

private theorem agree_31 (d : Decoded) (hf : d.file = "b_cond.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 31) (project s) = some (project (execInstPure (instruction 31) s)) := by
  rw [site_31 d hf]; exact branch_law s 3 18446744073709551564#64

private theorem agree_32 (d : Decoded) (hf : d.file = "b_uncond.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 32) (project s) = some (project (execInstPure (instruction 32) s)) := by
  rw [site_32 d hf]; compare_body cmd32

private theorem agree_33 (d : Decoded) (hf : d.file = "subs_addsub_shift.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 33) (project s) = some (project (execInstPure (instruction 33) s)) := by
  rw [site_33 d hf]; compare_body cmd33

private theorem agree_35 (d : Decoded) (hf : d.file = "add_addsub_imm.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 35) (project s) = some (project (execInstPure (instruction 35) s)) := by
  rw [site_35 d hf]; compare_body cmd35

private theorem agree_36 (d : Decoded) (hf : d.file = "b_cond.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 36) (project s) = some (project (execInstPure (instruction 36) s)) := by
  rw [site_36 d hf]; compare_body cmd36

private theorem agree_37 (d : Decoded) (hf : d.file = "subs_addsub_shift.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 37) (project s) = some (project (execInstPure (instruction 37) s)) := by
  rw [site_37 d hf]; compare_body cmd37

private theorem agree_38 (d : Decoded) (hf : d.file = "orr_log_shift.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 38) (project s) = some (project (execInstPure (instruction 38) s)) := by
  rw [site_38 d hf]; compare_body cmd38

private theorem agree_39 (d : Decoded) (hf : d.file = "b_cond.xml") (s : Cpu) :
    exec jumpPC d (Local.frozenEnv 39) (project s) = some (project (execInstPure (instruction 39) s)) := by
  rw [site_39 d hf]; exact branch_law s 3 18446744073709551492#64

theorem sites_agree (i : Fin 41) (hi : usesCore i = true) (d : Decoded)
    (hd : decode (loadedWord i).toNat = some d) (s : Cpu) :
    exec jumpPC d (Local.frozenEnv i) (project s) =
      some (project (Arm64.execInstPure (instruction i) s)) := by
  have hf : d.file = fileAt i := by simpa [hd] using files_checked i
  match i with
  | ⟨0, _⟩ => exact agree_0 d hf s
  | ⟨1, _⟩ => exact agree_1 d hf s
  | ⟨2, _⟩ => exact agree_2 d hf s
  | ⟨3, _⟩ => exact agree_3 d hf s
  | ⟨4, _⟩ => exact agree_4 d hf s
  | ⟨5, _⟩ => exact agree_5 d hf s
  | ⟨6, _⟩ => exact agree_6 d hf s
  | ⟨7, _⟩ => exact agree_7 d hf s
  | ⟨8, _⟩ => exact agree_8 d hf s
  | ⟨9, _⟩ => exact agree_9 d hf s
  | ⟨10, _⟩ => exact agree_10 d hf s
  | ⟨11, _⟩ => exact False.elim (Bool.noConfusion hi)
  | ⟨12, _⟩ => exact agree_12 d hf s
  | ⟨13, _⟩ => exact agree_13 d hf s
  | ⟨14, _⟩ => exact False.elim (Bool.noConfusion hi)
  | ⟨15, _⟩ => exact False.elim (Bool.noConfusion hi)
  | ⟨16, _⟩ => exact agree_16 d hf s
  | ⟨17, _⟩ => exact agree_17 d hf s
  | ⟨18, _⟩ => exact agree_18 d hf s
  | ⟨19, _⟩ => exact agree_19 d hf s
  | ⟨20, _⟩ => exact agree_20 d hf s
  | ⟨21, _⟩ => exact False.elim (Bool.noConfusion hi)
  | ⟨22, _⟩ => exact False.elim (Bool.noConfusion hi)
  | ⟨23, _⟩ => exact agree_23 d hf s
  | ⟨24, _⟩ => exact agree_24 d hf s
  | ⟨25, _⟩ => exact False.elim (Bool.noConfusion hi)
  | ⟨26, _⟩ => exact agree_26 d hf s
  | ⟨27, _⟩ => exact agree_27 d hf s
  | ⟨28, _⟩ => exact agree_28 d hf s
  | ⟨29, _⟩ => exact agree_29 d hf s
  | ⟨30, _⟩ => exact agree_30 d hf s
  | ⟨31, _⟩ => exact agree_31 d hf s
  | ⟨32, _⟩ => exact agree_32 d hf s
  | ⟨33, _⟩ => exact agree_33 d hf s
  | ⟨34, _⟩ => exact False.elim (Bool.noConfusion hi)
  | ⟨35, _⟩ => exact agree_35 d hf s
  | ⟨36, _⟩ => exact agree_36 d hf s
  | ⟨37, _⟩ => exact agree_37 d hf s
  | ⟨38, _⟩ => exact agree_38 d hf s
  | ⟨39, _⟩ => exact agree_39 d hf s
  | ⟨40, _⟩ => exact False.elim (Bool.noConfusion hi)
  | ⟨n+41,h⟩ => omega

#print axioms sites_agree
end BinaryLCM.ASL.CoreLanguage
