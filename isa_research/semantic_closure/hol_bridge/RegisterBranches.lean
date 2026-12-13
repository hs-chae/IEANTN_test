import Branches

namespace HOLBridge.DeepMind
open Arm64
set_option maxRecDepth 15000

def regBranchWord (op : BitVec 2) (rn : BitVec 5) : BitVec 32 :=
  0x1ac#9 ++ op ++ 0x7c0#11 ++ rn ++ 0#5

theorem regBranchWord_nat : ∀ op rn,
    (regBranchWord op rn).toNat = 3592355840 + op.toNat * 2097152 + rn.toNat * 32 := by
  decide +kernel

def regBranchAction (op : BitVec 2) (n : BitVec 5) : Option Instr :=
  let rn := Reg.fromZRBits n
  if op = 0 then some (.br rn)
  else if op = 1 then some (.blr rn)
  else if op = 2 then some (.ret rn)
  else none

theorem regBranchDecode : ∀ op rn, decode (regBranchWord op rn) = regBranchAction op rn := by
  decide +kernel

theorem regBranchWord_mask : ∀ op rn, regBranchWord op rn &&& 0xff9ffc1f#32 = 0xd61f0000#32 := by
  decide +kernel

theorem regBranchWord_all (w : BitVec 32) :
    w &&& 0xff9ffc1f#32 = 0xd61f0000#32 ↔
    w = regBranchWord (w.extractLsb' 21 2) (w.extractLsb' 5 5) := by
  constructor
  · intro mask
    let full (k : Fin 32) := (w &&& 0xff9ffc1f#32).getLsbD k = (0xd61f0000#32).getLsbD k → w.getLsbD k =
      (regBranchWord (w.extractLsb' 21 2) (w.extractLsb' 5 5)).getLsbD k
    have bits : ∀ k : Fin 32, full k := by
      simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
      repeat' apply And.intro
      all_goals
        dsimp only [full]
        intro h
        simp (config := { decide := true }) only [regBranchWord, @BitVec.getLsbD_append 27 5,
          @BitVec.getLsbD_append 22 5, @BitVec.getLsbD_append 11 11, @BitVec.getLsbD_append 9 2,
          BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, Fin.val_zero, Fin.val_succ,
          Nat.reduceAdd, Nat.reduceSub, Bool.true_and,
          Bool.false_and, decide_true, decide_false,
          ite_true, ite_false] at h ⊢
        all_goals first | rfl | exact h | (change (_ && true) = _ at h; exact (Bool.and_true _).symm.trans h)
    exact BitVec.eq_of_getLsbD_eq (fun k hk => bits ⟨k,hk⟩ (congrArg (·.getLsbD k) mask))
  · intro h
    exact (congrArg (· &&& 0xff9ffc1f#32) h).trans (regBranchWord_mask ..)

private theorem op_cases : ∀ op : BitVec 2, op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by
  decide +kernel

private theorem step_if_none {O V : Type} [VmMeta V] (p : CpuProgram O V) (s t : CpuState O V)
    (run : s.status = .Running) (fetch : p.fetchMem s.mem s.pc = none) :
    Step p s t ↔ t = {s with status := .Halted} := by
  constructor
  · intro h
    cases h with
    | exec _ found _ => simp [fetch] at found
    | exec_svc _ found _ => simp [fetch] at found
    | halt_unmapped => rfl
  · rintro rfl
    exact .halt_unmapped run fetch

theorem regBranchStep {O V : Type} [VmMeta V] (p : CpuProgram O V) (s t : CpuState O V)
    (op : BitVec 2) (n : BitVec 5) (loaded : s.mem.read32 s.pc = regBranchWord op n) :
    Step p s t ↔ s.status = .Running ∧
      t = (if s.pc.toNat % 4 = 0 ∧ s.mem.canExec s.pc 4 = true ∧ op ≠ 3 then
        (if op = 1 then s.writeReg64 Reg.lr (s.pc + 4) else s).setPC (s.readReg64 (Reg.fromZRBits n))
        else {s with status := .Halted}) := by
  by_cases run : s.status = .Running
  · simp only [run, true_and]
    by_cases good : s.pc.toNat % 4 = 0 ∧ s.mem.canExec s.pc 4 = true
    · rcases good with ⟨aligned, permitted⟩
      have fetch : p.fetchMem s.mem s.pc = regBranchAction op n := by
        simp [CpuProgram.fetchMem, aligned, permitted, loaded, regBranchDecode]
      rcases op_cases op with rfl | rfl | rfl | rfl
      all_goals simp [regBranchAction] at fetch
      all_goals simp [aligned, permitted]
      all_goals first
        | exact step_if_none p s t run fetch
        | (rw [step_of_fetch p s t _ run fetch (by simp)]; rfl)
    · have bad : s.pc.toNat % 4 ≠ 0 ∨ s.mem.canExec s.pc 4 = false := by
        by_cases a : s.pc.toNat % 4 = 0
        · exact Or.inr (Bool.eq_false_iff.mpr (fun e => good ⟨a,e⟩))
        · exact Or.inl a
      have miss : ¬(s.pc.toNat % 4 = 0 ∧ s.mem.canExec s.pc 4 = true ∧ op ≠ 3) := fun h =>
        good ⟨h.1,h.2.1⟩
      rw [ite_eq_right miss]
      exact noFetchStep p s t run bad
  · simp only [run, false_and, iff_false]
    intro h
    cases h <;> contradiction

theorem regBranchTrace (p : Program) (s t : State) (op : BitVec 2) (n : BitVec 5)
    (loaded : s.mem.read32 s.pc = regBranchWord op n) :
    stepEffects p s t = .pc s.pc ::
      (if s.pc.toNat % 4 = 0 ∧ s.mem.canExec s.pc 4 = true ∧ op ≠ 3 ∧ s.dit = false
       then [.nonDit [s.readReg64 (Reg.fromZRBits n)]] else []) := by
  unfold stepEffects CpuProgram.fetchMem
  by_cases a : s.pc.toNat % 4 = 0
  · cases e : s.mem.canExec s.pc 4 <;> simp [a,loaded,regBranchDecode]
    rcases op_cases op with rfl | rfl | rfl | rfl <;> cases d : s.dit <;>
      simp [regBranchAction,instEffects,instEffectsBase,isDitCovered,nonDitDataVals,d]
  · simp [a]

#print axioms regBranchWord_all
#print axioms regBranchDecode
#print axioms regBranchStep
#print axioms regBranchTrace
end HOLBridge.DeepMind
