import ScalarProcess.Stages

namespace ScalarProcess
open FreshFP FFTCore

/-- Exact instruction trace from the concrete process entry through both real calls. -/
theorem processTrace : trace Scalar.ops 10814 initial = some state10814 :=
  append _ 5411 5403 _ _ _ stage0 <|
  append _ 4 5399 _ _ _ stage1 <|
  append _ 5395 4 _ _ _ stage2 stage3

theorem accessorReturn :
    state5411.pc = 0x430008 ∧ state5411.x[31]! = processSP ∧
    state5411.x[0]! = fftwExpected[16]! ∧ state5411.fpsr = 16 := by decide +kernel

theorem inheritedCaller :
    state5415.pc = 0x400044 ∧ state5415.x[31]! = processSP-160 ∧
    state5415.x[0]! = state5415.x[31]! ∧ state5415.x[30]! = 0x430018 ∧
    state5415.fpsr = 16 ∧ state5415.flags = 6 ∧
    getMemIn Scalar.layout state5415 (state5415.x[31]!+144) = some fftwExpected[16]! := by
  decide +kernel

theorem outputReturn :
    state10810.pc = 0x430018 ∧ state10810.fpsr = 16 ∧
    (List.range 17).mapM (coeffAt state10810 state10810.x[31]!) = some fftwExpected.toList := by
  decide +kernel

def writeContract (s : S) : Prop :=
  s.pc = syscallPC ∧ s.x[8]! = 64 ∧ s.x[0]! = 1 ∧ s.x[2]! = 136 ∧
  s.x[1]! = processSP-160 ∧ s.x[31]! = s.x[1]! ∧ s.fpsr = 16 ∧
  (List.range 17).mapM (coeffAt s s.x[1]!) = some fftwExpected.toList ∧
  getMemIn Scalar.layout s (s.x[1]! + 144) = some fftwExpected[16]!

theorem writeArguments : writeContract state10814 := by
  unfold writeContract
  decide +kernel

/-- The raw SVC word at this PC lies in the executable wrapper segment. -/
theorem syscallWord : Strict.read harness syscallPC 4 = some 0xd4000001 := by decide +kernel

def untilWrite (code : Array (Option Instr)) : Nat → S → Option S
  | 0,s => if s.pc == syscallPC then some s else none
  | n+1,s =>
      if s.pc == syscallPC then some s else (step code s).bind (untilWrite code n)

private theorem atSyscall (code : Array (Option Instr)) (s : S) (h : s.pc = syscallPC) :
    step code s = none := by
  have noOp : executableHarness.val[(syscallPC - harnessLayout.im.textBase).toNat/4]? = some none := by
    decide +kernel
  simp [step, h, tickIn, noOp, syscallPC, startPC]

private theorem first (code : Array (Option Instr)) (n : Nat) (s t : S)
    (h : trace code n s = some t) (fin : t.pc = syscallPC) : untilWrite code n s = some t := by
  induction n generalizing s with
  | zero => simp [trace] at h; subst s; simp [untilWrite,fin]
  | succ n ih =>
    by_cases seen : s.pc = syscallPC
    · simp [trace,atSyscall code s seen] at h
    · cases e : step code s with
      | none => simp [trace,e] at h
      | some u =>
        simp [trace,e] at h
        simp [untilWrite, seen, e, ih u h]

/-- First write boundary, before execution of SVC and after the real wrapper marshals
    the output file descriptor, pointer, byte count, and AArch64 Linux syscall number. -/
theorem processFirstWrite :
    ∃ s, untilWrite Scalar.ops 10814 initial = some s ∧ writeContract s :=
  ⟨_, first _ _ _ _ processTrace writeArguments.1, writeArguments⟩

end ScalarProcess
