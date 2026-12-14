import CallerViews

namespace RoundEight
open Arm64 FreshTransfer RoundSeven
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

private theorem sys_instruction (s t : State) (i : Fin 41) :
    syscallTrace (instEffects s t (dmInstr i))=[] := by
  have base : syscallTrace (instEffectsBase s t (dmInstr i))=[] := by
    fin_cases i <;> first | rfl | (simp only [dmInstr,instEffectsBase]; split_ifs <;> rfl)
  unfold instEffects
  split
  · exact base
  · dsimp only
    cases nonDitDataVals s t (dmInstr i) (instEffectsBase s t (dmInstr i)) with
    | nil => exact base
    | cons x xs => simpa [syscallTrace,List.filterMap_append] using base

/-- The entire original Linux logical syscall projection is empty on every authenticated
    path, including both inputs used in the comparison and all admitted first returns. -/
theorem syscalls_empty {p s f tr} (path : Auth p s f tr) : syscallTrace tr=[] := by
  induction path with
  | refl => rfl
  | @step i a b _ _ _ _ _ _ fetched _ _ ih =>
    simp only [syscallTrace,List.filterMap_append] at *
    rw [List.append_eq_nil_iff]
    refine ⟨?_,ih⟩
    rw [stepEffects,fetched]
    exact sys_instruction a b i

#print axioms syscalls_empty
end RoundEight
