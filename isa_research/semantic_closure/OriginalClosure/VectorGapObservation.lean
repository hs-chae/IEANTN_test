import OriginalClosure.VectorGapCount
import OriginalClosure.FloatingApplications
import OriginalClosure.RawAddFFT

namespace OriginalClosure.VectorGap
open Arm64 HOLBridge HOLBridge.Physical
open HOLBridge.FamilyMemory (bytesAt)

def atDest (s : Arm64.State) (v : BitVec 128) : Arm64.State :=
  {s with vregs:=VRegFile.empty.write 0 v}

/-- Original DIT-off output includes both halves of the old destination even
    for a vector add which the original evaluator declares unsupported. -/
theorem original_trace (p : Program) (s t : Arm64.State) (v : BitVec 128)
    (raw : s.mem.read32 s.pc=0x4e62d480) (ok : admitted s) (dit : s.dit=false) :
    stepEffects p (atDest s v) t=
      [.pc s.pc,.nonDit [0,0,0,0,v.truncate 64,(v >>> 64).truncate 64]] := by
  have raw' : (atDest s v).mem.read32 (atDest s v).pc=0x4e62d480 := raw
  rw [trace p _ t (by decide +kernel : domain 0x4e62d480) raw']
  have cond : admitted (atDest s v) ∧ (atDest s v).dit=false := ⟨ok,dit⟩
  rw [ite_eq_left cond]
  have rn : (0x4e62d480#32).extractLsb' 5 5=4 := by decide
  have rm : (0x4e62d480#32).extractLsb' 16 5=2 := by decide
  have rd : (0x4e62d480#32).extractLsb' 0 5=0 := by decide
  simp [observed,rn,rm,rd,atDest,vregWords,VRegFile.read,VRegFile.write,VRegFile.empty]

theorem original_choices (p : Program) (s t : Arm64.State)
    (raw : s.mem.read32 s.pc=0x4e62d480) (ok : admitted s) (dit : s.dit=false) :
    stepEffects p (atDest s 0) t ≠ stepEffects p (atDest s 1) t := by
  rw [original_trace p s t 0 raw ok dit,original_trace p s t 1 raw ok dit]
  simp

theorem workload (choice : Bool) (seed : BitVec 128) (p : Program) (s t : Arm64.State)
    (raw : s.mem.read32 s.pc=0x4e62d480) {left : Physical.State} (image : bytesAt left.arch 0x4e62d480)
    (R : Physical.State → Physical.State → Prop) (cert : interpret threeSameFP R) :
    (∃ u, OriginalClosure.NormalVectorMachine.step choice seed RoundFifteen.vector=some u ∧
      u.pc=0x210b38 ∧ u.lo[0]! = 1 ∧ u.fpsr=0) ∧ (∀ u, ¬R left u) ∧
    (Step p s t ↔ s.status=.Running ∧ t=result s 0x4e62d480) ∧
    stepEffects p s t=.pc s.pc :: (if admitted s ∧ s.dit=false then [.nonDit (observed s 0x4e62d480)] else []) :=
  ⟨(FloatingAbsence.vector_separation choice seed image).1,
    compared p s t (by decide +kernel) raw image R cert⟩

end OriginalClosure.VectorGap
