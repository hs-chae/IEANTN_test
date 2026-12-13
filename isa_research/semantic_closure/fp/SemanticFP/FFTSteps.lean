import SemanticFP.OperandAccuracy
import FreshFP.FFTCore

namespace SemanticFP.FFT
open FreshFP FFTCore Arm

def current (l : Layout) (code : Array (Option Instr)) (s : S) : Option Instr :=
  code[(s.pc-l.im.textBase).toNat/4]?.join

def formatValid (l : Layout) (code : Array (Option Instr)) (s : S) : Prop :=
  match current l code s with
  | some (.bin op _ n m both) =>
    admissible (translate op) s.lo[n]! s.lo[m]! ∧
      (both = true → admissible (translate op) s.hi[n]! s.hi[m]!)
  | _ => True

def roundingValid (l : Layout) (code : Array (Option Instr)) (s : S) : Prop :=
  match current l code s with
  | some (.bin op _ n m both) =>
    ProducedWord (translate op) s.lo[n]! s.lo[m]! ∧
    (both = true → ProducedWord (translate op) s.hi[n]! s.hi[m]!)
  | _ => True

def valid (l : Layout) (code : Array (Option Instr)) (s : S) : Prop :=
  formatValid l code s ∧ roundingValid l code s

/-- Replace arithmetic by rational Arm helpers and update FPSR in architectural
lane order. The fetch/decode, register projections and non-arithmetic instruction
bodies are the frozen workload machine. -/
def step (l : Layout) (code : Array (Option Instr)) (s : S) : Option S := do
  if s.pc.toNat % 4 != 0 then none else
  match ← current l code s with
  | .bin op d n m both =>
    let (lo,lx) ← sourceBinary (translate op) s.lo[n]! s.lo[m]!
    let (hi,hx) ← if both then sourceBinary (translate op) s.hi[n]! s.hi[m]! else some (0,false)
    let t := vw {s with pc := s.pc+4} d lo hi
    return {t with fpsr := RegisterSource.inexactFPSR (RegisterSource.inexactFPSR s.fpsr lx) hx}
  | _ => tickIn l code s

theorem lane_flags (f : ℕ) (l h : Bool) :
    f ||| (if l || h then 16 else 0) = updateFPSR (updateFPSR f l) h := by
  cases l <;> cases h <;> simp [updateFPSR,Nat.or_assoc]

private theorem format_step_correct (l : Layout) (code : Array (Option Instr)) (s t : S)
    (h : tickIn l code s = some t) : formatValid l code s ∧ step l code s = some t := by
  by_cases al : (s.pc.toNat % 4 != 0) = true
  · simp [tickIn,al] at h
  cases co : current l code s with
  | none =>
    have z := co
    unfold current at z
    simp [tickIn,al,z] at h
  | some op =>
    cases op <;> try exact ⟨by simp [formatValid,co],by simpa [step,RegisterSource.inexact_eq,←binary_source_agrees,al,co] using h⟩
    case bin op d n m both =>
      have ci := co
      unfold current at ci
      simp [tickIn,al,ci] at h
      rw [operate_eq_reference] at h
      cases lo : binary64 (translate op) s.lo[n]! s.lo[m]! with
      | none => simp [lo] at h
      | some lv =>
        have vlo := (admitted_iff_return _ _ _).2 ⟨_,lo⟩
        obtain ⟨low,ix⟩ := lv
        cases both with
        | false =>
          refine ⟨by simpa [formatValid,co] using vlo,?_⟩
          cases ix <;> simpa [step,RegisterSource.inexact_eq,←binary_source_agrees,al,co,lo,updateFPSR] using h
        | true =>
          simp [lo] at h
          rw [operate_eq_reference] at h
          cases hi : binary64 (translate op) s.hi[n]! s.hi[m]! with
          | none => simp [hi] at h
          | some hv =>
            obtain ⟨high,ixh⟩ := hv
            have vhi := (admitted_iff_return _ _ _).2 ⟨_,hi⟩
            exact ⟨by simpa [formatValid,co] using And.intro vlo vhi,
              by cases ix <;> cases ixh <;> simpa [step,RegisterSource.inexact_eq,←binary_source_agrees,al,co,lo,hi,updateFPSR,Nat.or_assoc] using h⟩

theorem step_correct (l : Layout) (code : Array (Option Instr)) (s t : S)
    (h : tickIn l code s = some t) : valid l code s ∧ step l code s = some t := by
  obtain ⟨input,stepEq⟩ := format_step_correct _ _ _ _ h
  refine ⟨⟨input,?_⟩,stepEq⟩
  unfold roundingValid
  cases co : current l code s with
  | none => trivial
  | some ins =>
    cases ins <;> try trivial
    case bin op d n m both =>
      have z := input
      simp only [formatValid,co] at z
      exact ⟨produced_word _ _ _ z.1,fun h => produced_word _ _ _ (z.2 h)⟩

theorem run_eq (l : Layout) (code : Array (Option Instr)) (n : ℕ) (s : S) :
    run (tickIn l code) n s = traceIn l code n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [run,traceIn]; cases tickIn l code s <;> simp [ih]

theorem path_of_trace {l : Layout} {code : Array (Option Instr)} {n : ℕ} {s t : S}
    (h : traceIn l code n s = some t) : Path (step l code) (valid l code) n s t :=
  checkedPath (step_correct l code) ((run_eq ..).trans h)

end SemanticFP.FFT
