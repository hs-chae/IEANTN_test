import ASL.MemoryFrame

set_option maxRecDepth 10000
namespace BinaryLCM.Reference
open Arm64

abbrev Tick := State → Option State

/-- Finite all-path execution to the first return. The transition is functional.
An inaccessible fetch, unsupported operation or synchronous fault yields none;
there is no constructor for proceeding from a fault. -/
inductive FirstReturn (tick : Tick) (t : State) : Option State → Prop
  | here (hr : t.pc = 0x410020#64) : FirstReturn tick t (some t)
  | step (s : State) (beforeReturn : s.pc ≠ 0x410020#64)
      (allNext : FirstReturn tick t (tick s)) : FirstReturn tick t (some s)

def runCall (tick : Tick) : Nat → Option State → Option State
  | _, none => none
  | 0, some s => if s.pc = 0x410020#64 then some s else none
  | n+1, some s => if s.pc = 0x410020#64 then some s else runCall tick n (tick s)

theorem FirstReturn.terminates {tick t a} (h : FirstReturn tick t a) :
    ∃ bound, runCall tick bound a = some t := by
  induction h with
  | here hr => exact ⟨0,by simp [runCall,hr]⟩
  | step s hr _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1,by simpa [runCall,hr] using hn⟩

/-- The only instruction-level input needed by the trace induction. This condition
is discharged for the source interpreter before any application result is exported. -/
def LiveAgreement (tick : Tick) : Prop :=
  ∀ (f : Fast) (s : Cpu), f.pc < 41 → Represents s f → Writable s.mem f.emit →
    (∀ w ∈ f.emit.toList, ∃ k : Fin 512, w.1 = slot k) →
    CodeImage s.mem → tick (project s) = some (project (execInstPure (instruction f.pc) s))

private theorem not_return : ∀ i : Fin 41, site i ≠ 0x410020#64 := by decide

private theorem trace_returns {tick : Tick} (agree : LiveAgreement tick)
    {f g : Fast} {writes : List Store} (h : Trace f writes g) (returnedPC : g.pc = 41)
    (valid : ∀ w ∈ writes, ∃ i : Fin 512, w.1 = slot i) {cpu : Cpu}
    (rep : Represents cpu f) (layout : Layout cpu.mem) (image : CodeImage cpu.mem) :
    ∃ t : Cpu, FirstReturn tick (project t) (some (project cpu)) ∧
      Represents t g ∧ BinaryLCM.PreservesABI cpu t ∧ t.mem = writes.foldl applyStore cpu.mem := by
  induction h generalizing cpu with
  | done =>
    have hp : (project cpu).pc = 0x410020#64 := by
      change cpu.pc = _
      rw [rep.pc,returnedPC]; rfl
    exact ⟨cpu,.here hp,rep,⟨rfl,fun _ _ => rfl,rfl⟩,rfl⟩
  | @step f g ws active rest ih =>
    have ve := fun w hw => valid w (List.mem_append_left ws hw)
    obtain ⟨writable,nextLayout⟩ := layout_emit layout f.emit ve
    obtain ⟨u,_,unique,hu,abi,mem⟩ := model_step active.1 rep layout writable
    let i : Fin 41 := ⟨f.pc,active.1⟩
    have fetch : program.fetchMem cpu.mem cpu.pc = some (instruction f.pc) := rep.pc ▸ layout.fetch i
    have ueq := unique _ (Step.exec rep.running fetch (noSvc i))
    have hr := agree f cpu active.1 rep writable ve image
    rw [ueq] at hr
    obtain ⟨t,total,ht,abi',memory⟩ := ih returnedPC
      (fun w hw => valid w (List.mem_append_right _ hw)) hu (mem ▸ nextLayout)
      (mem ▸ codeImage_emit image f.emit ve)
    have live : (project cpu).pc ≠ 0x410020#64 := by
      change cpu.pc ≠ _
      rw [rep.pc]
      exact not_return i
    refine ⟨t,.step _ live (hr ▸ total),ht,
      ⟨abi'.sp.trans abi.sp, fun k hk => (abi'.gpr k hk).trans (abi.gpr k hk),
        abi'.vregs.trans abi.vregs⟩,?_⟩
    simpa only [mem,List.foldl_append] using memory

structure Post (tick : Tick) (s t : State) : Prop where
  returns : FirstReturn tick t (some s)
  pc : t.pc = 0x410020#64
  count : t.readX 0 = 454#64
  abi : PreservesABI s t
  memory : t.mem = storeResult s.mem (sequentialStores reference)
  readable : ∀ i : Fin 512, t.mem.accessible .read (slot i) 8 = true

theorem transfer {tick : Tick} (agree : LiveAgreement tick) (s : State) (valid : ValidEntry s) :
    ∃ t, Post tick s t ∧ readback t = reference := by
  let cpu := realize s
  have vh := valid_realize valid
  obtain ⟨f,rep,layout,trace,slots⟩ := valid_trace vh
  obtain ⟨t,total,rt,abi,mem⟩ := trace_returns agree trace rfl slots rep layout (codeImage_entry vh)
  have ct : t.regs.regs 0#5 = 454#64 := rt.x0
  have mt : t.mem = BinaryLCM.storeResult cpu.mem (sequentialStores reference) := mem
  have outT := BinaryLCM.readback_eq ct mt
  refine ⟨project t,⟨?_,rt.pc,ct,?_,?_,?_⟩,(readback_project t).trans outT⟩
  · simpa only [project_realize] using total
  · simpa only [project_realize] using abi_project abi
  · change projectMemory t.mem = _
    rw [mt,project_storeResult]
    change storeResult (projectMemory (realizeMemory s.mem)) _ = _
    rw [project_realizeMemory]
  · intro i
    change (projectMemory t.mem).accessible .read (slot i) 8 = _
    rw [accessible_read_project,mt,storeResult_canRead]; exact vh.readable i

end BinaryLCM.Reference
