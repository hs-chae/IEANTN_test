/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Entry
import BinaryLCM.Stores
import BinaryLCM.Run
import BinaryLCM.ReferenceData

namespace BinaryLCM
open Arm64

/-- Fixed input domain at the routine entry. Code words and mapping permissions, the five
    arguments, the link register, PC and running status are the only caller obligations.
    Existing output contents, stack, callee-saved state, scratch registers and flags are free. -/
structure ValidEntry (s : Cpu) : Prop where
  running : s.status = .Running
  pc : s.pc = 0x400000#64
  lr : s.regs.regs 30#5 = 0x410020#64
  x0 : s.regs.regs 0#5 = 3273#64
  x1 : s.regs.regs 1#5 = 89693#64
  x2 : s.regs.regs 2#5 = 125#64
  x3 : s.regs.regs 3#5 = 512#64
  x4 : s.regs.regs 4#5 = 0x420008#64
  code : ∀ i : Fin 41, s.mem.read32 (site i) = initialMemory.read32 (site i)
  execute : ∀ i : Fin 41, s.mem.canExec (site i) 4 = true
  writable : ∀ i : Fin 512, s.mem.canWrite (slot i) 8 = true
  readable : ∀ i : Fin 512, s.mem.canRead (slot i) 8 = true

set_option maxRecDepth 12000 in
private theorem initial_exec : ∀ i : Fin 41, initialMemory.canExec (site i) 4 = true :=
  by decide +kernel

private theorem layout_of_valid {s : Cpu} (h : ValidEntry s) : Layout s.mem := by
  refine ⟨fun i => ?_, h.writable⟩
  have hf := initial_fetch i
  simpa only [CpuProgram.fetchMem, h.execute i, initial_exec i, h.code i] using hf

private def scratchOf (s : Cpu) : Fast where
  pc := 0
  x0 := 0
  x1 := 0
  x2 := 0
  x3 := 0
  x4 := 0
  x8 := s.regs.regs 8#5
  x9 := s.regs.regs 9#5
  x10 := s.regs.regs 10#5
  x11 := s.regs.regs 11#5
  x12 := s.regs.regs 12#5
  x13 := s.regs.regs 13#5
  c := s.pstate.c
  z := s.pstate.z

private theorem valid_rep {s : Cpu} (h : ValidEntry s) : Represents s (entry (scratchOf s)) :=
  ⟨h.running, h.pc, h.lr, rfl, rfl, h.x0, h.x1, h.x2, h.x3, h.x4, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A concrete entry with the actual program bytes, every prescribed argument and valid memory. -/
def initialCpu : Cpu where
  pc := 0x400000#64
  regs := ⟨fun n =>
    match n.toNat with
    | 0 => 3273 | 1 => 89693 | 2 => 125 | 3 => 512
    | 4 => 0x420008 | 30 => 0x410020 | _ => 0⟩
  mem := initialMemory
  os := ()

theorem initialCpu_valid : ValidEntry initialCpu :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, initial_exec, initial_writable, initial_readable⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem stores_eq_reference : Hints.stores = sequentialStores reference := by decide +kernel

private theorem reference_length_eq : reference.length = 454 := by decide +kernel
private theorem reference_fits : reference.all (fun n => decide (n < 2^64)) = true :=
  by decide +kernel

private theorem stores_valid {xs : List Nat} {start : Nat} (h : start + xs.length ≤ 512) :
    ∀ w ∈ sequentialStores xs start, ∃ i : Fin 512, w.1 = slot i := by
  induction xs generalizing start with
  | nil => simp [sequentialStores]
  | cons x xs ih =>
    intro w hw
    change w ∈ (_, _) :: sequentialStores xs (start+1) at hw
    simp only [List.length_cons] at h
    rcases List.mem_cons.mp hw with hw | hw
    · subst w
      exact ⟨⟨start, by omega⟩, rfl⟩
    · exact ih (by omega) w hw

/-- Read exactly the word count returned in x0, starting at the caller's output pointer. -/
def readback (s : Cpu) : List Nat :=
  (List.range (s.regs.regs 0#5).toNat).map (fun i => (s.mem.read64 (slot i)).toNat)

theorem readback_eq {s t : Cpu}
    (hc : t.regs.regs 0#5 = 454#64)
    (hm : t.mem = storeResult s.mem (sequentialStores reference)) :
    readback t = reference := by
  have hn := reference_length_eq
  have cap : reference.length ≤ 512 := by omega
  apply List.ext_getElem
  · simp only [readback, List.length_map, List.length_range, hc, hn]
    rfl
  · intro i _ hi
    simp only [readback, List.getElem_map, List.getElem_range, hm,
      output_readback _ _ cap ⟨i, hi⟩]
    have hw := List.all_eq_true.mp reference_fits reference[i] (List.getElem_mem ..)
    exact Nat.mod_eq_of_lt (of_decide_eq_true hw)

/-- A successful return includes standard-ISA reachability and unavoidable termination
    at the returned state, its memory, ABI preservation and result count. -/
structure Success (s t : Cpu) : Prop where
  steps : Steps program s t
  terminates : StepReaches program (· = t) s
  running : t.status = .Running
  pc : t.pc = 0x410020#64
  count : t.regs.regs 0#5 = 454#64
  abi : PreservesABI s t
  memory : t.mem = storeResult s.mem (sequentialStores reference)
  readable : ∀ i : Fin 512, t.mem.canRead (slot i) 8 = true

def Returned (t : Cpu) : Prop := Success initialCpu t

/-- Every output word in the witnessed call is architecturally readable after the return. -/
theorem Returned.readable {t : Cpu} (h : Returned t) (i : Fin 512) :
    t.mem.canRead (slot i) 8 = true := Success.readable h i

/-- Reuse the original certified execution prefix with a second operational semantics.
The store bound and entry representation are conclusions for every valid caller. -/
theorem valid_trace {s : Cpu} (h : ValidEntry s) :
    ∃ f, Represents s f ∧ Layout s.mem ∧ Trace f (sequentialStores reference) Hints.returned ∧
      ∀ w ∈ sequentialStores reference, ∃ i : Fin 512, w.1 = slot i := by
  have trace := entry_trace (scratchOf s)
  rw [stores_eq_reference] at trace
  exact ⟨_, valid_rep h, layout_of_valid h, trace,
    stores_valid (by rw [reference_length_eq]; decide)⟩

/-- Every ABI-valid call of the selected instance terminates in the same success case,
    with the full chronological store footprint and the entire returned output list. -/
theorem producer_correct {s : Cpu} (h : ValidEntry s) :
    ∃ t : Cpu, Success s t ∧ readback t = reference := by
  have run := entry_trace (scratchOf s)
  rw [stores_eq_reference] at run
  have bound : 0 + reference.length ≤ 512 := by rw [reference_length_eq]; decide
  obtain ⟨t, steps, total, repr, abi, hm⟩ :=
    trace_sound run (stores_valid bound) (valid_rep h) (layout_of_valid h)
  have count : t.regs.regs 0#5 = 454#64 := repr.x0
  have mem : t.mem = storeResult s.mem (sequentialStores reference) := hm
  have readable (i : Fin 512) : t.mem.canRead (slot i) 8 = true := by
    rw [mem, storeResult_canRead]
    exact h.readable i
  exact ⟨t, ⟨steps, total, repr.running, repr.pc, count, abi, mem, readable⟩, readback_eq count mem⟩

/-- No external execution or success witness is needed at the fixed computation boundary. -/
theorem fixed_output_eq : ∃ t : Cpu, Returned t ∧ readback t = reference :=
  producer_correct initialCpu_valid

end BinaryLCM
