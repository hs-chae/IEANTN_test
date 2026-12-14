import LCMClosure.PrimeTrial
import LCMClosure.DivisionMachine
import LCMClosure.DivisionConsumer

namespace LCMClosure.DivisionTrace
open Arm64 BinaryLCM HOLBridge FreshTransfer
set_option maxHeartbeats 2500000
set_option maxRecDepth 65536

inductive Before (p : Program) : Arm64.State → Arm64.State → List Effect → Prop where
  | refl (s) : Before p s s []
  | next {s t u tr} (live : s.pc ≠ FreshA64.Application.stop.toBitVec)
      (unique : ∀ q, Step p s q ↔ q=t) (tail : Before p t u tr) :
      Before p s u (stepEffects p s t ++ tr)

theorem Before.trace {s t tr} (prior : Before p s t tr) : StepsTrace p s t tr := by
  induction prior with
  | refl s => exact .refl s
  | next live unique rest ih => exact .step ((unique _).mpr rfl) ih

/-- Any completed walk from the same entry must contain this exact prior. -/
theorem Before.split {s t tr} (prior : Before p s t tr) {f full}
    (walk : StepsTrace p s f full) (last : f.pc=FreshA64.Application.stop.toBitVec) :
    ∃ suffix, full=tr++suffix ∧ StepsTrace p t f suffix := by
  induction prior generalizing full with
  | refl s => exact ⟨full,rfl,walk⟩
  | next live unique rest ih =>
    cases walk with
    | refl => exact (live last).elim
    | step edge tail =>
      obtain rfl := (unique _).mp edge
      obtain ⟨endTrace,eq,trail⟩ := ih tail
      exact ⟨endTrace,by rw [eq,List.append_assoc],trail⟩

/-- A fetched original prior retaining the surrounding site's entry code and
    permissions. It stops at any reached candidate, before the first return. -/
theorem trace_prefix (p : Program) {a b : FreshA64.State} (path : FreshA64.Application.Path a b)
    (loaded : FreshA64.Application.CodeLoaded a.mem) (s : Arm64.State) (rel : project s=a)
    (run : s.status=.Running) (grants : Grants s.mem) :
    ∃ t tr, Before p s t tr ∧ project t=b ∧ t.status=.Running ∧ Grants t.mem ∧
      FreshA64.Application.CodeLoaded (project t).mem := by
  induction path generalizing s with
  | refl a => exact ⟨s,[],.refl _,rel,run,grants,rel ▸ loaded⟩
  | cons live _ checked _ ih =>
    subst_vars
    obtain ⟨j,h⟩ := checked_edge _ _ loaded (checked tight tight_OK)
    have pc : s.pc=(FreshTransfer.site j).toBitVec := congrArg UInt64.toBitVec h.pc
    have hf := fetch_for_site p s j (pc ▸ aligned j) (pc ▸ grants.code j) h.image
    have ok : StoreOK j s := by
      intro atStore
      obtain ⟨k,addr⟩ := h.store atStore
      have convert : FreshA64.Application.slot k.val=FreshTransfer.slot k := by
        simp only [FreshA64.Application.slot,FreshTransfer.slot,Nat.toUInt64,UInt64.ofNat_add]; rfl
      have e := congrArg UInt64.toBitVec (addr.trans convert)
      change s.regs.read 4 + (s.regs.read 0 <<< 3) = (FreshTransfer.slot k).toBitVec at e
      rw [e]; exact grants.output k
    obtain ⟨corr,frame,perm⟩ := agree_at j s ok
    let next := execInstPure (dmInstr j) s
    have step : Step p s next := .exec run hf (FreshTransfer.decodes j).2.2
    obtain ⟨t,tr,rest,eq,rt,gt,lt⟩ := ih h.loaded next (corr.trans h.exec)
      ((congrArg Prod.fst frame).trans run) (grants.transport perm)
    have atSite : s.pc ≠ FreshA64.Application.stop.toBitVec := fun h => live (congrArg UInt64.ofBitVec h)
    exact ⟨t,_,.next atSite (fun t => DeepMind.step_of_fetch p s t (dmInstr j) run hf (FreshTransfer.decodes j).2.2) rest,eq,rt,gt,lt⟩

/-- This operand event belongs to a genuinely executed original division.
    DIT is arbitrary. All scratch registers and preexisting output bytes retain
    the original PrimeCover calling convention. -/
theorem each (p : Program) (s : Arm64.State) (entry : FreshA64.Application.Entry (project s))
    (running : s.status=.Running) (grant : Grants s.mem) (i : Fin FreshA64.Application.expected.length) :
    ∃ t u tr, Before p s t tr ∧ (∀ v, Step p t v ↔ v=u) ∧ t.pc=0x400054#64 ∧
      stepEffects p t u = [.pc 0x400054, .divOp .W64 false (BitVec.ofNat 64 FreshA64.Application.expected[i.val]) 2] := by
  obtain ⟨f,walk,pc,prime,two⟩ := PrimeTrial.each (project s) entry i
  obtain ⟨t,tr,path,h,run,g,code⟩ := trace_prefix p walk entry.2.1 s rfl running grant
  rw [←h] at pc prime two
  have loc : t.pc=(FreshTransfer.site 21).toBitVec := congrArg UInt64.toBitVec pc
  have raw : t.mem.read32 t.pc=UnsignedDivision.word 11 12 13 := by
    rw [loc,fetch_bytes]
    exact (congrArg UInt32.toBitVec ((code 21).trans (words_match 21))).trans (by decide +kernel)
  have aligned : t.pc.toNat%4=0 := loc ▸ FreshTransfer.aligned 21
  have exec : t.mem.canExec t.pc 4=true := loc ▸ g.code 21
  have x : t.readReg64 (.gpr 11)=BitVec.ofNat 64 FreshA64.Application.expected[i.val] :=
    congrArg UInt64.toBitVec prime
  have y : t.readReg64 (.gpr 12)=2#64 := congrArg UInt64.toBitVec two
  let w := UnsignedDivision.word 11 12 13
  obtain ⟨dom,op,width,rn,rm,_⟩ := UnsignedDivision.original_fields 11 12 13
  have bytes := (FamilyMemory.fetched_bytes ..).mp raw
  have unique := Division.unique_running p t w dom bytes run
  refine ⟨t,Division.outcome t w,tr,path,fun v => ⟨unique.2 v,fun e => e ▸ unique.1⟩,loc,?_⟩
  have trace := Division.fullTrace p t (Division.outcome t w) w dom bytes
  change Division.divOp (Division.code w)=some false at op
  change Division.width w=.W64 at width
  change Division.rn w=.gpr 11 at rn
  change Division.rm w=.gpr 12 at rm
  rw [ite_eq_left ⟨aligned,exec⟩,op] at trace
  have atpc : t.pc=0x400054#64 := loc
  rw [width,rn,rm] at trace
  change stepEffects p t (Division.outcome t w) = [Effect.pc t.pc,Effect.divOp .W64 false (t.readReg64 (.gpr 11)) (t.readReg64 (.gpr 12))] at trace
  rw [atpc,x,y] at trace
  exact trace

private theorem addEffects {p : Program} {s t : Arm64.State} {done : Arm64.State → Prop}
    (steps : StepsUntil p done s t) : ∃ tr, StepsTrace p s t tr := by
  induction steps with
  | refl s => exact ⟨[],.refl s⟩
  | step live edge tail ih => obtain ⟨tr,path⟩ := ih; exact ⟨_,.step edge path⟩

/-- One original first-return execution contains all 454 chosen divisions.
    The first operand of each actual division agrees with the word read at the
    corresponding returned slot. The denominator at each witness is two. -/
theorem at_return (p : Program) (s : Arm64.State) (entry : FreshA64.Application.Entry (project s))
    (run : s.status=.Running) (grants : Grants s.mem) :
    ∃ f tr, StepsUntil p (fun q => q.pc=FreshA64.Application.stop.toBitVec) s f ∧
      StepsTrace p s f tr ∧ OriginalOutput s f ∧ ∀ i : Fin 454,
        ∃ a b post pre tail, Before p s a pre ∧ Step p a b ∧ StepsTrace p b f tail ∧
          tr=pre++[Effect.pc 0x400054,Effect.divOp .W64 false post 2]++tail ∧
          f.mem.read64 (FreshA64.Application.slot i.val).toBitVec=post := by
  obtain ⟨⟨f,steps,out,_,_⟩,_⟩ := original_machine_returns p s entry run grants
  obtain ⟨tr,path⟩ := addEffects steps
  refine ⟨f,tr,steps,path,out,?_⟩
  intro i
  have h : i.val < FreshA64.Application.expected.length := by rw [FreshA64.Application.expected_length]; exact i.isLt
  obtain ⟨a,b,pre,prior,one,pc,effects⟩ := each p s entry run grants ⟨i.val,h⟩
  obtain ⟨rest,trace,restPath⟩ := prior.split path out.1
  cases restPath with
  | refl => exact (by decide : (0x400054#64) ≠ FreshA64.Application.stop.toBitVec) (pc.symm.trans out.1) |>.elim
  | @step _ middle _ tail edge remaining =>
    obtain rfl := (one _).mp edge
    refine ⟨a,middle,BitVec.ofNat 64 FreshA64.Application.expected[i.val],pre,tail,prior,(one _).mpr rfl,remaining,?_,?_⟩
    · rw [trace,effects,List.append_assoc]
    · have word := (out.2.2.2 i).trans (getElem!_pos FreshA64.Application.expected i.val h)
      simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using congrArg (BitVec.ofNat 64) word

end LCMClosure.DivisionTrace
