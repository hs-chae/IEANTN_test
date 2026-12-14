import LCMClosure.DivisionDecoder

namespace LCMClosure.UnsignedDivision
open Arm64 BinaryLCM HOLBridge

theorem input (s : Cpu) (r : BitVec 5) :
    FreshA64.getX (FreshTransfer.project s).regs r.toNat =
    UInt64.ofBitVec (s.readReg64 (Reg.fromZRBits r)) := by
  have h : r.toNat=31 ↔ r=31#5 := ⟨fun p => BitVec.eq_of_toNat_eq p,fun p => by rw [p]; rfl⟩
  by_cases z : r=31#5
  · subst r; rfl
  · simp [FreshA64.getX,FreshTransfer.project,FreshTransfer.regs,Reg.fromZRBits,CpuState.readReg64,h,z,r.isLt]

theorem independent (s : Cpu) (n m d : BitVec 5) :
    FreshA64.exec (.udiv d.toNat n.toNat m.toNat) (FreshTransfer.project s) =
      FreshTransfer.project (Division.result s (word n m d) false) := by
  obtain ⟨_,_,width,rn,rm,rd⟩ := original_fields n m d
  have iz (w : BitVec 64) : UInt64.ofBitVec w=0 ↔ w=0 := UInt64.toBitVec_inj.symm
  have zz : d.toNat=31 ↔ d=31#5 := ⟨fun p => BitVec.eq_of_toNat_eq p,fun p => by rw [p]; rfl⟩
  simp only [Division.result,width,rn,rm,rd,Division.quotient,FreshA64.exec,FreshA64.eval,input,
    Bool.false_eq_true,↓reduceIte,CpuState.writeReg,CpuState.readReg,beq_iff_eq,iz]
  by_cases zr : d=31#5
  · subst d; rfl
  · simp only [Reg.fromZRBits,beq_iff_eq,ite_eq_right zr,CpuState.writeReg64,CpuState.advancePC,
      FreshA64.Effect.putX,zz,FreshA64.applyEffect,Option.getD,FreshTransfer.project,FreshTransfer.regs_write]
    split <;> first | rfl | split <;> rfl

theorem shared_source (p : CpuProgram Unit Unit) (s : Cpu) (n m d : BitVec 5)
    (bytes : s.mem.read32 s.pc=word n m d) (align : s.pc.toNat%4=0)
    (grant : s.mem.canExec s.pc 4=true) (live : s.status=.Running) :
    ∃ u, (∀ t, Step p s t ↔ t=u) ∧
      source n m d (Reference.project s)=some (Reference.project u) ∧
      (FreshA64.decode (.ofBitVec (s.mem.read32 s.pc))).map
        (fun i => FreshA64.exec i (FreshTransfer.project s))=some (FreshTransfer.project u) := by
  obtain ⟨u,one,src⟩ := real_step p s n m d bytes align grant live
  obtain ⟨dom,op,_⟩ := original_fields n m d
  have each := (Division.fullStep p s u _ dom ((FamilyMemory.fetched_bytes ..).mp bytes)).mp ((one _).mpr rfl)
  have actual : u=Division.result s (word n m d) false := by simpa [Division.outcome,align,grant,op] using each.2
  exact ⟨u,one,src,by rw [bytes,fresh_decode,Option.map_some,independent,actual]⟩

end LCMClosure.UnsignedDivision
