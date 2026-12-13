import SemanticFP.OperandAccuracy
import SemanticFP.Compare
import SemanticFP.CompareSource
import SemanticFP.Controls
import FreshFP.StrictReturn

namespace SemanticFP.Nu
open FreshFP Strict Arm

def current (im : Image) (code : Array (Option Op)) (s : State) : Option Op :=
  code[(s.pc-im.textBase).toNat/4]?.join

def formatValid (im : Image) (code : Array (Option Op)) (s : State) : Prop :=
  match current im code s with
  | some (.bin op _ n m) => admissible (translate op) s.v[n]! s.v[m]!
  | some (.select _ _ _ c) => c = 4 ∨ c = 9
  | some (.cmp n m) => (∃ a, unpack64 s.v[n]! = some a) ∧ (∃ b, unpack64 s.v[m]! = some b)
  | _ => True

def roundingValid (im : Image) (code : Array (Option Op)) (s : State) : Prop :=
  match current im code s with
  | some (.bin op _ n m) => ProducedWord (translate op) s.v[n]! s.v[m]!
  | _ => True

def valid (im : Image) (code : Array (Option Op)) (s : State) : Prop :=
  formatValid im code s ∧ roundingValid im code s

def step (im : Image) (code : Array (Option Op)) (s : State) : Option State := do
  if s.pc.toNat % 4 != 0 then none else
  match ← current im code s with
  | .bin op d n m =>
    let (bits,ix) ← sourceBinary (translate op) s.v[n]! s.v[m]!
    return {s with pc := s.pc+4,v := s.v.set! d bits,fpsr := RegisterSource.inexactFPSR s.fpsr ix}
  | .select d n m c =>
    return {s with pc := s.pc+4,v := s.v.set! d (if condHolds c s.flags then s.v[n]! else s.v[m]!)}
  | .cmp n m =>
    return {s with pc := s.pc+4,flags := ← CompareSource.fixed s.v[n]! s.v[m]!}
  | _ => tick im code s

private theorem format_step_correct (im : Image) (code : Array (Option Op)) (s t : State)
    (h : tick im code s = some t) : formatValid im code s ∧ step im code s = some t := by
  by_cases al : (s.pc.toNat % 4 != 0) = true
  · simp [tick,al] at h
  cases co : current im code s with
  | none =>
    have z := co
    unfold current at z
    simp [tick,al,z] at h
  | some op =>
    cases op <;> try exact ⟨by simp [formatValid,co],by simpa [step,RegisterSource.inexact_eq,CompareSource.fixed_eq,←binary_source_agrees,al,co] using h⟩
    case bin op d n m =>
      have ci := co
      unfold current at ci
      simp [tick,al,ci] at h
      rw [operate_eq_reference] at h
      cases lo : binary64 (translate op) s.v[n]! s.v[m]! with
      | none => simp [lo] at h
      | some lv =>
        obtain ⟨v,ix⟩ := lv
        have vv := (admitted_iff_return _ _ _).2 ⟨_,lo⟩
        refine ⟨by simpa [formatValid,co] using vv,?_⟩
        cases ix <;> simpa [step,RegisterSource.inexact_eq,CompareSource.fixed_eq,←binary_source_agrees,al,co,lo,updateFPSR] using h
    case select d n m c =>
      have ci := co
      unfold current at ci
      simp [tick,al,ci] at h
      cases b : hasCond c s.flags with
      | none => simp [b] at h
      | some v =>
        obtain ⟨domain,truth⟩ := cond_of_success _ _ _ b
        exact ⟨by simpa [formatValid,co] using domain,by simpa [step,RegisterSource.inexact_eq,CompareSource.fixed_eq,←binary_source_agrees,al,co,truth,b] using h⟩
    case cmp n m =>
      have ci := co
      unfold current at ci
      simp [tick,al,ci] at h
      rw [compare_eq_reference] at h
      refine ⟨?_,by simpa [step,RegisterSource.inexact_eq,CompareSource.fixed_eq,←binary_source_agrees,al,co] using h⟩
      unfold compare64 at h
      cases a : unpack64 s.v[n]! <;> cases b : unpack64 s.v[m]! <;> simp [a,b] at h
      simp [formatValid,co,a,b]

theorem step_correct (im : Image) (code : Array (Option Op)) (s t : State)
    (h : tick im code s = some t) : valid im code s ∧ step im code s = some t := by
  obtain ⟨input,stepEq⟩ := format_step_correct _ _ _ _ h
  refine ⟨⟨input,?_⟩,stepEq⟩
  unfold roundingValid
  cases co : current im code s with
  | none => trivial
  | some ins =>
    cases ins <;> try trivial
    case bin op d n m =>
      apply produced_word
      simpa [formatValid,co] using input

theorem run_eq (im : Image) (code : Array (Option Op)) (n : ℕ) (s : State) :
    run (tick im code) n s = trace im code n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [run,trace]; cases tick im code s <;> simp [ih]

theorem path_of_trace {im : Image} {code : Array (Option Op)} {n : ℕ} {s t : State}
    (h : trace im code n s = some t) : Path (step im code) (valid im code) n s t :=
  checkedPath (step_correct im code) ((run_eq ..).trans h)

theorem strictNu :
    ∃ t, Path (step FreshFP.strictNu (table FreshFP.strictNu))
      (valid FreshFP.strictNu (table FreshFP.strictNu)) 12245 nuStart t ∧
      t.pc = 0x430010 ∧ t.v[0]! = 0x3ea54461706c938b ∧ t.fpsr = 0x10 :=
  ⟨_,path_of_trace completeTrace,strictNuValue⟩

end SemanticFP.Nu
