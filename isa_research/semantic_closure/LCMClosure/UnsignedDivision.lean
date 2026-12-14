import LCMClosure.NativeEndpoint
import Division
import LCMClosure.LegacyRounding

namespace LCMClosure.UnsignedDivision
open Arm64 BinaryLCM BinaryLCM.ASL BinaryLCM.ASL.Multiply
open HOLBridge
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def word (n m d : BitVec 5) := Division.word true 2 n m d

def parameters (n m d : BitVec 5) : Params := ⟨d,n,m,none,some 64,none,some true,none⟩

/-- Execute the actual parsed operation and use the real-valued reference
    library for RoundTowardsZero, register access, and the unsigned conversion. -/
noncomputable def source (n m d : BitVec 5) (s : Reference.State) : Option Reference.State := do
  let code ← Offside.program Inputs.udiv
  let .next last ← code.run (serviceWith LegacyRounding.library (parameters n m d)) ⟨s,[],none⟩ | none
  return last.state.advance

theorem source_value (n m d : BitVec 5) (s : Reference.State) :
    source n m d s = some ((s.writeX d (if s.readX m == 0 then 0 else s.readX n / s.readX m)).advance) := by
  unfold source
  rw [divide_source,LegacyRounding.library_eq,library_correct]
  exact divide_run (parameters n m d) s rfl rfl

theorem original_fields (n m d : BitVec 5) :
    Division.outside (word n m d) ∧ Division.divOp (Division.code (word n m d))=some false ∧
    Division.width (word n m d)=.W64 ∧ Division.rn (word n m d)=Reg.fromZRBits n ∧
    Division.rm (word n m d)=Reg.fromZRBits m ∧ Division.rd (word n m d)=Reg.fromZRBits d := by
  obtain ⟨sf,op,rn,rm,rd⟩ := Division.raw_fields true 2 n m d
  exact ⟨(Division.outside_word ..).mpr (by unfold Division.outsideCode; decide), (congrArg Division.divOp op).trans rfl,
    (congrArg RegWidth.ofBool sf).trans rfl,
    congrArg Reg.fromZRBits rn,congrArg Reg.fromZRBits rm,congrArg Reg.fromZRBits rd⟩

theorem read_zr (s : Cpu) (r : BitVec 5) :
    (Reference.project s).readX r=s.readReg64 (Reg.fromZRBits r) := by
  by_cases z : r=31#5
  · subst r; rfl
  · simp only [Reg.fromZRBits,beq_iff_eq,ite_eq_right z]; exact Reference.readX_project s r

theorem write_zr (s : Cpu) (r : BitVec 5) (v : BitVec 64) :
    Reference.project (s.writeReg64 (Reg.fromZRBits r) v)=(Reference.project s).writeX r v := by
  by_cases z : r=31#5
  · subst r; rfl
  · simp only [Reg.fromZRBits,beq_iff_eq,ite_eq_right z]; exact Reference.project_writeX s r v

theorem produced (s : Cpu) (n m d : BitVec 5) :
    source n m d (Reference.project s) =
      some (Reference.project (Division.result s (word n m d) false)) := by
  obtain ⟨_,_,width,rn,rm,rd⟩ := original_fields n m d
  rw [source_value,Division.result,width,rn,rm,rd]
  simp only [Reference.project_advance,CpuState.writeReg,CpuState.readReg,write_zr,
    read_zr,Division.quotient,Bool.false_eq_true,↓reduceIte,beq_iff_eq]

/-- For every one of the 32768 X64 unsigned words, the unique fetched original
    successor supplies exactly the state produced by the parsed Arm operation. -/
theorem real_step (p : CpuProgram Unit Unit) (s : Cpu) (n m d : BitVec 5)
    (bytes : s.mem.read32 s.pc=word n m d) (align : s.pc.toNat%4=0)
    (grant : s.mem.canExec s.pc 4=true) (live : s.status=.Running) :
    ∃ u, (∀ t, Step p s t ↔ t=u) ∧ source n m d (Reference.project s)=some (Reference.project u) := by
  obtain ⟨domain,op,_⟩ := original_fields n m d
  refine ⟨Division.result s _ false,?_,produced ..⟩
  intro t
  simpa [Division.outcome,align,grant,live,op] using
    Division.fullStep p s t _ domain ((HOLBridge.FamilyMemory.fetched_bytes ..).mp bytes)

end LCMClosure.UnsignedDivision
