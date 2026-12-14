import TestBranchSimulation
import CondSimulation
import SelectSimulation

namespace OriginalClosure.BranchFamilies
open Arm64 HOLBridge HOLBridge.StatePorts HOLBridge.FamilyMemory

inductive Test | flags | compare | bit
inductive Kind | jump | test (form : Test) | ccmp | csel

def selector : Kind → BitVec 32 × BitVec 32
  | .jump => (0x7c000000,0x14000000) | .test .flags => (0xff000010,0x54000000)
  | .test .compare => (0x7e000000,0x34000000) | .test .bit => (0x7e000000,0x36000000)
  | .ccmp => (0x3fe00410,0x3a400000) | .csel => (0x3fe00800,0x1a800000)

def testForm (w : BitVec 32) : Test → TestBranch.Form
  | .flags => TestBranch.flagsOf w | .compare => TestBranch.compareOf w | .bit => TestBranch.bitOf w

def rebuild (w : BitVec 32) : Kind → BitVec 32
  | .jump => HOLBridge.DeepMind.branchWord (w.getLsbD 31) (w.extractLsb' 0 26)
  | .test k => TestBranch.word (testForm w k)
  | .ccmp => Conditional.recover w
  | .csel => Select.recover w

theorem exact_words (k : Kind) (w : BitVec 32) :
    w &&& (selector k).1=(selector k).2 ↔ w=rebuild w k := by
  cases k with
  | jump => exact DirectBranch.raw_complete w
  | test t => cases t with
              | flags => exact TestBranch.flags_complete w
              | compare => exact TestBranch.compare_complete w
              | bit => exact TestBranch.bit_complete w
  | ccmp => exact Conditional.raw_complete w
  | csel => exact Select.raw_complete w

def comparison [VmMeta V] (p : CpuProgram O V) (s : NativeFields (DirectBranch.History E))
    (y : CpuState O V) (w : BitVec 32) : Kind → Prop
  | .jump => DirectBranch.Bidirectional p s y (w.getLsbD 31) (w.extractLsb' 0 26)
  | .test t => TestBranch.Bidirectional p s y (testForm w t)
  | .ccmp => Conditional.Bidirectional p s y (w.getLsbD 31) (w.getLsbD 30) (w.getLsbD 11)
      (w.extractLsb' 5 5) (w.extractLsb' 16 5) (w.extractLsb' 12 4) (w.extractLsb' 0 4)
  | .csel => Select.Bidirectional p s y (w.getLsbD 31) (w.getLsbD 30) (w.getLsbD 10)
      (w.extractLsb' 5 5) (w.extractLsb' 16 5) (w.extractLsb' 0 5) (w.extractLsb' 12 4)

def deniedCanAgree (y : CpuState O V) (w : BitVec 32) : Kind → Prop
  | .jump => w.extractLsb' 0 26=0 ∧ (w.getLsbD 31=true → y.regs.read 30=y.pc+4)
  | .test t => TestBranch.taken (testForm w t) (dm y)=true ∧ TestBranch.zero (testForm w t)
  | .ccmp | .csel => False

/-- A denied fetch preserves the shared architectural observation precisely
when the native operation would already leave it unchanged. This includes
zero-displacement taken branches and a restored link register where relevant. -/
theorem whole [VmMeta V] (p : CpuProgram O V) (k : Kind) (w : BitVec 32)
    (s : NativeFields (DirectBranch.History E)) (y : CpuState O V)
    (hit : w &&& (selector k).1=(selector k).2) (related : Related s y) (img : bytesAt s.arch w) :
    comparison p s y w k ↔ if y.pc.toNat%4=0 then
      y.status=.Running ∧ (y.mem.canExec y.pc 4=true ∨ deniedCanAgree y w k) else y.status≠.Running := by
  have image : bytesAt s.arch (rebuild w k) := (exact_words k w).mp hit ▸ img
  cases k with
  | jump => exact DirectBranch.all_outcomes_iff _ _ _ _ _ related image
  | test t => exact TestBranch.all_outcomes_iff _ _ _ _ related image
  | ccmp => simpa only [comparison,deniedCanAgree,or_false] using
      Conditional.all_outcomes_iff p s y _ _ _ _ _ _ _ related image
  | csel => simpa only [comparison,deniedCanAgree,or_false] using
      Select.all_outcomes_iff p s y _ _ _ _ _ _ _ related image

/-- The SB conditional-compare register/immediate rows split the original
Linux outer selector on just one physical bit. -/
theorem compare_split (w : BitVec 32) :
    (w &&& 0x3fe00410#32=0x3a400000#32) ↔
      w &&& 0x3fe00c10#32=0x3a400000#32 ∨ w &&& 0x3fe00c10#32=0x3a400800#32 := by
  have high : 0x3fe00c10#32=0x3fe00410#32 ||| (1#32 <<< 11) := by decide
  constructor
  · intro matchRow
    rw [high,BitVec.and_or_distrib_left,matchRow]
    have zeroAt (i : Nat) : (0 : BitVec 32).getLsbD i=false := by simp
    have low : w &&& (1#32 <<< 11) = if w.getLsbD 11 then (1#32 <<< 11) else 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have singleton : ∀ j : Fin 32, (1#32 <<< 11).getLsbD j = decide (j.val=11) := by decide +kernel
      have atIndex := singleton ⟨i,hi⟩
      change (1#32 <<< 11).getLsbD i = decide (i=11) at atIndex
      by_cases same : i=11
      · subst i
        cases h : w.getLsbD 11 <;> simp only [BitVec.getLsbD_and,h,atIndex,decide_true,
          Bool.true_and,Bool.false_and,Bool.false_eq_true,↓reduceIte,zeroAt]
      · have off : (1#32 <<< 11).getLsbD i=false := atIndex.trans (decide_eq_false same)
        cases h : w.getLsbD 11 <;> simp only [BitVec.getLsbD_and,off,Bool.and_false,
          Bool.false_eq_true,↓reduceIte,zeroAt]
    rw [low]; cases w.getLsbD 11 <;> decide
  · intro h
    have project : w &&& 0x3fe00410#32 = (w &&& 0x3fe00c10#32) &&& 0x3fe00410#32 := by
      rw [BitVec.and_assoc]; rfl
    rw [project]
    rcases h with a|a <;> rw [a] <;> decide

end OriginalClosure.BranchFamilies
