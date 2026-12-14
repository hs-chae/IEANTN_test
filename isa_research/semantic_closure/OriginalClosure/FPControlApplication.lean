import OriginalClosure.FPControlFetch
import OriginalClosure.ScalarApplications

namespace OriginalClosure.FPControl
open SemanticFP FreshFP

abbrev strictCode := Strict.table strictNu

def nuStep (choice : Bool) (s : Strict.State) : Option Strict.State :=
  let raw := Scalar.wordAt strictNu ((s.pc-strictNu.textBase).toNat/4)
  match Nu.current strictNu strictCode s with
  | some (.cmp ..) => if s.pc.toNat%4!=0 then none else cmpStep raw choice s
  | some (.select ..) => if s.pc.toNat%4!=0 then none else selStep raw choice s
  | _ => Scalar.nuStep strictNu strictCode choice s

private theorem index {arr : Array (Option Strict.Op)} {i : Nat} {v : Strict.Op} (h : arr[i]?.join=some v) :
    arr[i]?=some (some v) := by
  cases q : arr[i]? with
  | none => simp [q] at h
  | some val => simpa [q] using h

theorem valid_step (choice : Bool) (s : Strict.State) (valid : Nu.nuValid s) :
    nuStep choice s=Nu.nuStep s := by
  cases atPC : Nu.current strictNu strictCode s with
  | none => simp [nuStep,atPC,Scalar.nu_step_eq _ _ Scalar.nu_bound,Nu.nuStep,strictCode]
  | some ins =>
    have checked := Scalar.bound_at strict_image (index atPC)
    cases ins <;> try (solve | simp [nuStep,atPC,Scalar.nu_step_eq _ _ Scalar.nu_bound,Nu.nuStep,strictCode])
    case cmp n m =>
      obtain ⟨⟨a,ax⟩,⟨b,by'⟩⟩ := (show (∃ a, Arm.unpack64 s.v[n]! = some a) ∧
          (∃ b, Arm.unpack64 s.v[m]! = some b) by simpa [Nu.formatValid,atPC] using valid.1)
      have port := cmp_checked checked choice s ax by'
      by_cases al : s.pc.toNat%4=0
      · cases hh : CompareSource.fixed s.v[n]! s.v[m]! <;> simp [nuStep,Nu.nuStep,Nu.step,atPC,al,port,hh,strictCode] at *
      · simp [nuStep,Nu.nuStep,Nu.step,atPC,al,strictCode]
    case select d n m c =>
      have port := sel_checked checked choice s
      by_cases al : s.pc.toNat%4=0 <;> simp [nuStep,Nu.nuStep,Nu.step,atPC,al,port,strictCode] at *

theorem own_refines (s t : Strict.State)
    (step : Strict.tick strictNu strictCode s=some t) :
    Nu.nuValid s ∧ ∀ choice, nuStep choice s=some t := by
  obtain ⟨valid,ref⟩ := Nu.step_correct strictNu strictCode s t step
  exact ⟨valid,fun choice => (valid_step choice s valid).trans ref⟩

theorem transfer {s t k} (h : First Nu.nuStep Nu.nuValid Nu.atReturn k s t) :
    Scalar.EveryFirst nuStep Nu.nuValid Nu.atReturn k s t := by
  induction h with
  | hit s stop => exact .hit s stop
  | next pre valid st _ ih => exact .next pre valid (fun choice => (valid_step choice _ valid).trans st) ih

theorem recover {s t k} (h : Scalar.EveryFirst nuStep Nu.nuValid Nu.atReturn k s t) :
    First Nu.nuStep Nu.nuValid Nu.atReturn k s t := by
  induction h with
  | hit s stop => exact .hit s stop
  | next pre valid st _ ih => exact .next pre valid ((valid_step false _ valid).symm.trans (st false)) ih

theorem readback {t : Strict.State} (p : Scalar.EveryFirst nuStep Nu.nuValid Nu.atReturn 12245 Strict.nuStart t) :
    t.pc=0x430010 ∧ t.v[0]! = 0x3ea54461706c938b ∧ t.fpsr=16 ∧
    (∃ d, Arm.unpack64 t.v[0]! = some d ∧ |(d.real : ℝ)-FKS2Numerics.v1.nuAsympE30| ≤ (1:ℝ)/10^15) ∧
    (63376:ℝ)/10^11 < FKS2Numerics.v1.nuAsympE30 ∧ FKS2Numerics.v1.nuAsympE30 ≤ (6339:ℝ)/10^10 := by
  have reference := recover p
  obtain ⟨pc,bits,status⟩ := Nu.readback reference
  exact ⟨pc,bits,status,Nu.return_error reference,Nu.returned_thresholds reference⟩

theorem strict_bound :
    ∃ t, Scalar.EveryFirst nuStep Nu.nuValid Nu.atReturn 12245 Strict.nuStart t ∧ t.fpsr=16 ∧
      (∃ d, Arm.unpack64 t.v[0]! = some d ∧ |(d.real : ℝ)-FKS2Numerics.v1.nuAsympE30| ≤ (1:ℝ)/10^15) ∧
      (63376:ℝ)/10^11 < FKS2Numerics.v1.nuAsympE30 ∧ FKS2Numerics.v1.nuAsympE30 ≤ (6339:ℝ)/10^10 := by
  obtain ⟨t,source⟩ := Nu.firstReturn
  have path := transfer source
  obtain ⟨_,_,status,errorBound,thresholds⟩ := readback path
  exact ⟨t,path,status,errorBound,thresholds⟩

end OriginalClosure.FPControl
