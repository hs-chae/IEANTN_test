import SemanticFP.Applications

namespace SemanticFP
set_option maxRecDepth 65536
open FreshFP FFTCore Arm

/-- A first hit consumes exactly n steps and forbids the stop predicate at any
earlier state. Every step retains its operand admission proof. -/
inductive First {S : Type} (step : S → Option S) (valid stop : S → Prop) : ℕ → S → S → Prop
  | hit (s) : stop s → First step valid stop 0 s s
  | next {s u t n} : ¬stop s → valid s → step s = some u → First step valid stop n u t →
      First step valid stop (n+1) s t

theorem Path.first {S : Type} {step : S → Option S} {valid stop : S → Prop}
    {n : ℕ} {s t : S} (p : Path step valid n s t)
    (endAt : stop t) (stuck : ∀ u, stop u → step u = none) : First step valid stop n s t := by
  induction p with
  | stop u => exact .hit _ endAt
  | next ok st _ ih =>
    refine .next (fun h => ?_) ok st (ih endAt)
    rw [stuck _ h] at st
    contradiction

theorem First.path {S : Type} {step : S → Option S} {valid stop : S → Prop}
    {n : ℕ} {s t : S} (p : First step valid stop n s t) : Path step valid n s t := by
  induction p with
  | hit => exact .stop _
  | next _ ok st _ ih => exact .next ok st ih

namespace Nu
open Strict

abbrev atReturn (s : State) := s.pc = 0x430010
abbrev nuStep := step FreshFP.strictNu (table FreshFP.strictNu)
abbrev nuValid := valid FreshFP.strictNu (table FreshFP.strictNu)

private theorem stopped (s : State) (h : atReturn s) : nuStep s = none := by
  change s.pc = 0x430010 at h
  have bad : decodedNu[((0x430010:UInt64)-FreshFP.strictNu.textBase).toNat/4]? = none := by decide
  simp [nuStep,step,current,h,checkedDecode,bad]

theorem firstReturn : ∃ t, First nuStep nuValid atReturn 12245 nuStart t := by
  obtain ⟨t,p,pc,_,_⟩ := strictNu
  exact ⟨t,p.first pc stopped⟩

theorem readback {t : State} (p : First nuStep nuValid atReturn 12245 nuStart t) :
    t.pc = 0x430010 ∧ t.v[0]! = 0x3ea54461706c938b ∧ t.fpsr = 0x10 := by
  obtain ⟨u,q,h⟩ := strictNu
  exact p.path.deterministic q ▸ h

end Nu
namespace Process
open ScalarProcess

abbrev atWrite (s : S) := s.pc = syscallPC

private theorem stopped (s : S) (h : atWrite s) : step Scalar.ops s = none := by
  have miss : executableHarness.val[(syscallPC-harnessLayout.im.textBase).toNat/4]? = some none :=
    by decide +kernel
  change s.pc = syscallPC at h
  simp [step,FFT.step,FFT.current,h,miss,syscallPC,startPC]

theorem firstWrite : ∃ t, First (step Scalar.ops) (valid Scalar.ops) atWrite 10814 initial t :=
  let ⟨t,p,h⟩ := firstWritePath
  ⟨t,p.first h.1 stopped⟩

theorem writeArgumentsAtFirst {t : S}
    (p : First (step Scalar.ops) (valid Scalar.ops) atWrite 10814 initial t) : writeContract t :=
  readback_of_path p.path

end Process
end SemanticFP
