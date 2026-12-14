import TrialReach
import UniqueTrace

namespace RoundSix
open Arm64 FreshTransfer LCMClosure HOLBridge
open LCMClosure.DivisionTrace
open FreshA64.Application (expected)
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

/-- Public state witness for folding the following MSUB/CBZ into the same original execution. -/
structure AtTrial (s : Arm64.State) (n d : Nat) : Prop where
  running : s.status=.Running
  pc : s.pc=0x400054#64
  grants : Grants s.mem
  image : FreshA64.Application.CodeLoaded (project s).mem
  word : s.mem.read32 s.pc=UnsignedDivision.word 11 12 13
  numerator : s.readReg64 (.gpr 11)=BitVec.ofNat 64 n
  denominator : s.readReg64 (.gpr 12)=BitVec.ofNat 64 d

theorem original_trial (p : Program) (s : State) (entry : FreshA64.Application.Entry (project s))
    (running : s.status=.Running) (grant : Grants s.mem)
    (i : Fin expected.length) (j : Nat) (two : 2≤j) (sq : j*j≤expected[i.val]) :
    ∃ t u tr, Before p s t tr ∧ (∀ v, Step p t v ↔ v=u) ∧ AtTrial t expected[i.val] j ∧
      stepEffects p t u = [.pc 0x400054,.divOp .W64 false (.ofNat 64 expected[i.val]) (.ofNat 64 j)]
      ∧ expected[i.val]%j≠0 := by
  obtain ⟨f,walk,pc,num,den,rem⟩ := fresh_reached (project s) entry i j two sq
  obtain ⟨t,tr,path,h,run,g,code⟩ := trace_prefix p walk entry.2.1 s rfl running grant
  rw [←h] at pc num den
  have loc : t.pc=(FreshTransfer.site 21).toBitVec := congrArg UInt64.toBitVec pc
  have raw : t.mem.read32 t.pc=UnsignedDivision.word 11 12 13 := by
    rw [loc,fetch_bytes]
    exact (congrArg UInt32.toBitVec ((code 21).trans (words_match 21))).trans (by decide +kernel)
  have aligned : t.pc.toNat%4=0 := loc ▸ FreshTransfer.aligned 21
  have exec : t.mem.canExec t.pc 4=true := loc ▸ g.code 21
  have x : t.readReg64 (.gpr 11)=BitVec.ofNat 64 expected[i.val] := congrArg UInt64.toBitVec num
  have y : t.readReg64 (.gpr 12)=BitVec.ofNat 64 j := by
    change (t.readReg64 (.gpr 12)).toNat=j at den
    apply BitVec.eq_of_toNat_eq
    change _=j%2^64
    rw [←den,Nat.mod_eq_of_lt (BitVec.isLt _)]
  let w := UnsignedDivision.word 11 12 13
  obtain ⟨dom,op,width,rn,rm,_⟩ := UnsignedDivision.original_fields 11 12 13
  have bytes := (FamilyMemory.fetched_bytes ..).mp raw
  have unique := Division.unique_running p t w dom bytes run
  refine ⟨t,Division.outcome t w,tr,path,fun v => ⟨unique.2 v,fun e => e ▸ unique.1⟩,⟨run,loc,g,code,raw,x,y⟩,?_,rem⟩
  have trace := Division.fullTrace p t (Division.outcome t w) w dom bytes
  change Division.divOp (Division.code w)=some false at op
  change Division.width w=.W64 at width
  change Division.rn w=.gpr 11 at rn
  change Division.rm w=.gpr 12 at rm
  rw [ite_eq_left ⟨aligned,exec⟩,op,width,rn,rm] at trace
  change stepEffects p t (Division.outcome t w) = [Effect.pc t.pc,Effect.divOp .W64 false
    (t.readReg64 (.gpr 11)) (t.readReg64 (.gpr 12))] at trace
  have here : t.pc=0x400054#64 := loc
  rw [here,x,y] at trace
  exact trace

/-- Every denominator required by the square-root primality criterion occurs as an original
    executed operand on this one caller's unique first-return execution. -/
theorem trial_events (p : Program) (s : State) (entry : FreshA64.Application.Entry (project s))
    (running : s.status=.Running) (grants : Grants s.mem) :
    ∃ f tr, First p s f tr ∧ OriginalOutput s f ∧
      (∀ t es, First p s t es → t=f ∧ es=tr) ∧
      ∀ (i : Fin expected.length) (j : Nat), 2≤j → j*j≤expected[i.val] →
        ∃ a b pre tail, Before p s a pre ∧ Step p a b ∧ StepsTrace p b f tail ∧
          AtTrial a expected[i.val] j ∧
          stepEffects p a b = [.pc 0x400054,.divOp .W64 false (.ofNat 64 expected[i.val]) (.ofNat 64 j)] ∧
          tr=pre++[Effect.pc 0x400054,.divOp .W64 false (.ofNat 64 expected[i.val]) (.ofNat 64 j)]++tail ∧
          expected[i.val]%j≠0 := by
  obtain ⟨f,tr,walk,out,only⟩ := canonical p s entry running grants
  refine ⟨f,tr,walk,out,only,?_⟩
  intro i j two sq
  obtain ⟨a,b,pre,path,edge,site,effects,rem⟩ := original_trial p s entry running grants i j two sq
  obtain ⟨rest,eq,restPath⟩ := path.split walk.trace out.1
  cases restPath with
  | refl => exact (by decide : (0x400054#64) ≠ FreshA64.Application.stop.toBitVec) (site.pc.symm.trans out.1) |>.elim
  | @step _ middle _ tail step remaining =>
    obtain rfl := (edge _).mp step
    exact ⟨a,middle,pre,tail,path,step,remaining,site,effects,by rw [eq,effects,List.append_assoc],rem⟩

#print axioms trial_events
end RoundSix
