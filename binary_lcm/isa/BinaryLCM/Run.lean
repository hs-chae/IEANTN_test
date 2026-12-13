import BinaryLCM.Simulation
namespace BinaryLCM
open Arm64

private theorem layout_emit {m : Ram} (h : Layout m) (e : Option Store)
    (valid : ∀ w ∈ e.toList, ∃ i : Fin 512, w.1 = slot i) :
    Writable m e ∧ Layout (e.toList.foldl applyStore m) := by
  cases e with
  | none => exact ⟨by simp [Writable], h⟩
  | some w =>
    obtain ⟨i, addr⟩ := valid w (by simp)
    constructor
    · simpa [Writable, addr] using h.writable i
    · simpa [applyStore, addr] using write_slot h i w.2

/-- Every finite trace of the reflected machine gives the same architectural run from each
    represented entry state. Every architectural successor follows that run. The final memory
    is exactly the little-endian ISA stores, in chronological order. -/
theorem trace_sound {f g : Fast} {writes : List Store} (h : Trace f writes g)
    (valid : ∀ w ∈ writes, ∃ i : Fin 512, w.1 = slot i) {cpu : Cpu}
    (rep : Represents cpu f) (layout : Layout cpu.mem) :
    ∃ t : Cpu, Steps program cpu t ∧ StepReaches program (· = t) cpu ∧
      Represents t g ∧ PreservesABI cpu t ∧ t.mem = writes.foldl applyStore cpu.mem := by
  induction h generalizing cpu with
  | done =>
    exact ⟨_, .refl _, .here rfl, rep, ⟨rfl, fun _ _ => rfl, rfl⟩, rfl⟩
  | @step f g ws active tail ih =>
    obtain ⟨writable, nextLayout⟩ := layout_emit layout f.emit
      (fun w hw => valid w (List.mem_append_left ws hw))
    obtain ⟨u, step, unique, hu, abi, mem⟩ := model_step active.1 rep layout writable
    obtain ⟨t, steps, reaches, ht, abi', memory⟩ := ih
      (fun w hw => valid w (List.mem_append_right _ hw)) hu (mem ▸ nextLayout)
    refine ⟨t, .step step steps, .step rep.running ⟨u, step⟩ ?_, ht,
      ⟨abi'.sp.trans abi.sp, fun i hi => (abi'.gpr i hi).trans (abi.gpr i hi),
        abi'.vregs.trans abi.vregs⟩, ?_⟩
    · intro v hv
      exact unique v hv ▸ reaches
    · simpa only [mem, List.foldl_append] using memory

#print axioms trace_sound
end BinaryLCM
