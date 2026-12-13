import BranchSimulation
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace OriginalClosure.BranchLookahead
open Arm64 HOLBridge.DeepMind HOLBridge.StatePorts HOLBridge.DirectBranch

/-- Decode one original native jump observation from a complete pair of
    consecutive DeepMind steps, without consulting registers or instruction bytes. -/
def recover : List Effect → Option Jump
  | .pc a :: .pc b :: _ => some ⟨a,b,true⟩
  | _ => none

private theorem pc_head (p : Program) (s t : State) :
    ∃ es, stepEffects p s t = .pc s.pc :: es := by
  unfold stepEffects
  split <;> exact ⟨_,rfl⟩

theorem recovered (p : Program) (s t u : State) (link : Bool) (imm : BitVec 26)
    (loaded : s.mem.read32 s.pc = branchWord link imm) (pc : s.pc.toNat%4=0)
    (execute : s.mem.canExec s.pc 4=true) (first : Step p s t) (second : Step p t u)
    (h : HOLBridge.DirectBranch.History E) (v : NativeFields (HOLBridge.DirectBranch.History E))
    (native : nativeStep link imm ⟨dm s,h⟩ v) :
    ∃ e, recover (stepEffects p s t ++ stepEffects p t u) = some e ∧
      v.history = .inl e :: h ∧
      StepsTrace p s u (stepEffects p s t ++ stepEffects p t u) := by
  have bytes := (HOLBridge.FamilyMemory.fetched_bytes s _).mp loaded
  have run := (fullStep p s t link imm bytes).mp first
  have eq : t = doneState s link imm := by simpa [pc,execute] using run.2
  have dest : t.pc = s.pc+branchOffset imm := by rw [eq]; cases link <;> rfl
  obtain ⟨hist,trace⟩ := events p s t h v link imm bytes native
  obtain ⟨rest,next⟩ := pc_head p t u
  refine ⟨⟨s.pc,s.pc+branchOffset imm,true⟩,?_,hist,?_⟩
  · rw [trace,next,dest]; rfl
  · have suffix := StepsTrace.step second (.refl u)
    exact .step first (by simpa only [List.append_nil] using suffix)

def repeated (w : BitVec 32) : Mem LinuxVmMeta :=
  Mem.ofFn (fun a => w.extractLsb' (8*(a.setWidth 2).toNat) 8) (fun _ => some Perm.rx)

private theorem fetched_repeat (w : BitVec 32) (a : BitVec 64) (low : a.setWidth 2=0) :
    (repeated w).read32 a=w := by
  have add (i : BitVec 64) : (a+i).setWidth 2 = i.setWidth 2 := by
    rw [BitVec.setWidth_add a i (by decide : 2 ≤ 64),low]
    exact BitVec.zero_add _
  simp only [Mem.read32,Mem.read8,repeated,Mem.ofFn,add]
  change ((w.extractLsb' 24 8 ++ w.extractLsb' 16 8) ++ w.extractLsb' 8 8 ++ w.extractLsb' 0 8) = w
  bv_normalize

private theorem lowOffset (u : BitVec 26) : (branchOffset u).setWidth 2 = 0 := by
  unfold branchOffset
  bv_normalize

private theorem aligned {a : BitVec 64} (h : a.setWidth 2=0) : a.toNat%4=0 :=
  congrArg BitVec.toNat h

/-- Every displacement has a concrete, two-step, original execution. The
    second instruction is genuinely fetched from a periodic, read-only image. -/
theorem two_steps (p : Program) (link : Bool) (i : BitVec 26) :
    ∃ s t u : State, Step p s t ∧ Step p t u ∧
      stepEffects p s t = [.pc 0] ∧ recover (stepEffects p s t ++ stepEffects p t u) =
        some ⟨0,branchOffset i,true⟩ := by
  let w := branchWord link i
  let s : State := { (default : State) with status:=.Running, pc:=0, mem:=repeated w }
  let t := doneState s link i
  let u := doneState t link i
  have h : s.mem.read32 s.pc=w := fetched_repeat w 0 rfl
  have first := (branchStep p s t link i rfl rfl rfl h).mpr (by rfl)
  have target : t.pc=branchOffset i := by change 0#64 + branchOffset i = _; exact BitVec.zero_add _
  have mem : t.mem = repeated w := by cases link <;> rfl
  have live : t.status = .Running := by cases link <;> rfl
  have grant : t.mem.canExec t.pc 4=true := by rw [mem]; rfl
  have hi : t.pc.toNat%4=0 := target ▸ aligned (lowOffset i)
  have im : t.mem.read32 t.pc=w := by rw [mem,target]; exact fetched_repeat _ _ (lowOffset _)
  have second := (branchStep p t u link i live hi grant im).mpr (by rfl)
  have tr : stepEffects p s t = [.pc 0] := branchTrace p s t link i rfl rfl h
  obtain ⟨es,tail⟩ := pc_head p t u
  exact ⟨s,t,u,first,second,tr,by rw [tr,tail,target]; rfl⟩

/-- A single step's observations cannot determine even the displacement on
    this executable family; two consecutive original steps recover the jump. -/
theorem no_single_decoder (p : Program) :
    ¬ ∃ F : List Effect → BitVec 64, ∀ (i : BitVec 26) (s t u : State),
      Step p s t → Step p t u → stepEffects p s t=[.pc 0] →
      recover (stepEffects p s t ++ stepEffects p t u)=some ⟨0,branchOffset i,true⟩ →
      F (stepEffects p s t)=branchOffset i := by
  rintro ⟨F,h⟩
  have each (i : BitVec 26) : F [.pc 0] = branchOffset i := by
    obtain ⟨s,t,u,first,second,trace,target⟩ := two_steps p false i
    simpa only [trace] using h i s t u first second trace target
  exact (by decide : branchOffset 0 ≠ branchOffset 1) ((each 0).symm.trans (each 1))

end OriginalClosure.BranchLookahead

open Lean Meta Elab Command
run_cmd liftTermElabM do
  for n in [`recovered,`two_steps,`no_single_decoder] do
    let root := `OriginalClosure.BranchLookahead ++ n
    let ax ← collectAxioms root
    unless ax.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "unexpected axioms {ax}"
    logInfo m!"CHECKED {root}: {(← getConstInfo root).type}\nAXIOMS {ax}"
