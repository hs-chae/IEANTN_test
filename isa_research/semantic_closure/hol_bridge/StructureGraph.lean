import StructureAction
import RegMemoryDispatch

namespace HOLBridge.Physical.StructureGraph
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.FamilyMemory (ready ready_iff)

theorem compare [VmMeta Meta] (p : CpuProgram O Meta) (y : CpuState O Meta) (h : History) (n : BitVec 5)
    (R : State → State → Prop) (post : State) (result : CpuState O Meta) (permission : Bool)
    (native : ∀ t, R ⟨dm y,h⟩ t ↔ y.pc.toNat%4=0 ∧ (ready (dm y) n → t=post))
    (actual : ∀ u, Step p y u ↔ y.status=.Running ∧ u=(if StructureMemory.enabled y then
      if checkRegSPAligned y (Reg.fromSPBits n) then if permission then result else y.setStatus (.Exception "permission fault")
      else y.setStatus (.Exception "SP alignment fault") else {y with status:=.Halted}))
    (projected : post.arch=dm result) (advanced : result.pc=y.pc+4) :
    ((∀ t, R ⟨dm y,h⟩ t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, R ⟨dm y,h⟩ t ∧ Related t u)) ↔
      if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready (dm y) n ∧ permission=true
      else y.status≠.Running := by
  by_cases align : y.pc.toNat%4=0
  · rw [ite_eq_left align]
    have hit := (native post).mpr ⟨align,fun _ => rfl⟩
    constructor
    · intro bi
      obtain ⟨u,st,related⟩ := bi.1 post hit
      obtain ⟨run,out⟩ := (actual u).mp st
      have pc := congrArg Arch.pc (projected.symm.trans related)
      change result.pc=u.pc at pc
      rw [advanced,out] at pc
      have changed : y.pc+4#64≠y.pc := fun eqn =>
        (by decide : 4#64≠0#64) ((BitVec.add_right_inj y.pc).mp (eqn.trans (BitVec.add_zero y.pc).symm))
      by_cases ex : y.mem.canExec y.pc 4=true
      · rw [ite_eq_left ⟨align,ex⟩] at pc
        by_cases sp : checkRegSPAligned y (Reg.fromSPBits n)=true
        · rw [ite_eq_left sp] at pc
          by_cases allowed : permission=true
          · exact ⟨run,ex,(ready_iff ..).mpr sp,allowed⟩
          · rw [ite_eq_right allowed] at pc
            exact False.elim (changed pc)
        · rw [ite_eq_right sp] at pc
          exact False.elim (changed pc)
      · rw [ite_eq_right (fun e => ex e.2)] at pc
        exact False.elim (changed pc)
    · rintro ⟨run,ex,sp,allowed⟩
      have st (u : CpuState O Meta) : Step p y u ↔ u=result := by
        rw [actual,and_iff_right run,ite_eq_left ⟨align,ex⟩,ite_eq_left ((ready_iff ..).mp sp),ite_eq_left allowed]
      constructor
      · intro t ht
        obtain rfl := ((native t).mp ht).2 sp
        exact ⟨_,(st result).mpr rfl,projected⟩
      · intro u hu
        obtain rfl := (st u).mp hu
        exact ⟨_,hit,projected⟩
  · rw [ite_eq_right align]
    constructor
    · intro bi run
      obtain ⟨t,st,_⟩ := bi.2 _ ((actual _).mpr ⟨run,rfl⟩)
      exact align ((native t).mp st).1
    · intro stop
      exact ⟨fun t st => False.elim (align ((native t).mp st).1),fun u st => False.elim (stop ((actual u).mp st).1)⟩

#print axioms compare
end HOLBridge.Physical.StructureGraph
