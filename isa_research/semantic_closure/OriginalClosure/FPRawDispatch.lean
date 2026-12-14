import RawControl

namespace OriginalClosure.FPControl.Raw
open FreshFP SemanticFP

private def compareZero (choice : Bool) (w : BitVec 32) (s : Strict.State) : Option Strict.State := do
  let .compared (.done f t) ← run (Scalar.profile choice) .compareZero w (regs s) (by decide) s.flags s.fpsr | none
  return {s with pc := s.pc+4,flags := f,fpsr := t}

/-- These three handlers are selected by the fetched XML masks alone. -/
def step (choice : Bool) (s : Strict.State) : Option Strict.State := do
  let w ← Scalar.wordAt strictNu ((s.pc-strictNu.textBase).toNat/4)
  if accepts .compareRegs w then
    if s.pc.toNat%4!=0 then none else cmpStep (some w) choice s
  else if accepts .compareZero w then
    if s.pc.toNat%4!=0 then none else compareZero choice w s
  else if accepts .select w then
    if s.pc.toNat%4!=0 then none else selStep (some w) choice s
  else Scalar.nuStep strictNu strictCode choice s

set_option maxRecDepth 131072
set_option maxHeartbeats 6000000

private theorem all_words : Scalar.bound (fun i (_ : Option Strict.Op) => (Scalar.wordAt strictNu i).isSome) strictCode=true := by
  rw [show strictCode=Strict.decodedNu from Strict.checkedDecode]
  decide +kernel

private theorem missing {i} (h : Scalar.wordAt strictNu i=none) : strictCode[i]?.join=none := by
  cases entry : strictCode[i]? with
  | none => rfl
  | some v =>
    have present := Scalar.bound_at all_words entry
    simp [h] at present

theorem same (choice : Bool) (s : Strict.State) : step choice s=nuStep choice s := by
  let i := (s.pc-strictNu.textBase).toNat/4
  cases raw : Scalar.wordAt strictNu i with
  | none =>
    have pc : Nu.current strictNu strictCode s=none := missing raw
    simp [step,nuStep,raw,pc,Scalar.nuStep,Nu.step,i] at *
  | some w =>
    have flag (f : Form) : accepts f w=RoundThirteen.tableTag f (Nu.current strictNu strictCode s) :=
      RoundThirteen.raw_iff_table f i w raw
    cases pc : Nu.current strictNu strictCode s with
    | none => simp [step,nuStep,raw,flag,pc,RoundThirteen.tableTag,i] at *
    | some ins => cases ins <;> simp [step,nuStep,raw,flag,pc,RoundThirteen.tableTag,i] at *

theorem steps : step=nuStep := funext fun choice => funext (same choice)

theorem read_result {t : Strict.State}
    (p : Scalar.EveryFirst step Nu.nuValid Nu.atReturn 12245 Strict.nuStart t) :
    t.pc=0x430010 ∧ t.v[0]! = 0x3ea54461706c938b ∧ t.fpsr=16 ∧
    (∃ d, Arm.unpack64 t.v[0]! = some d ∧ |(d.real : ℝ)-FKS2Numerics.v1.nuAsympE30| ≤ (1:ℝ)/10^15) ∧
    (63376:ℝ)/10^11 < FKS2Numerics.v1.nuAsympE30 ∧ FKS2Numerics.v1.nuAsympE30 ≤ (6339:ℝ)/10^10 :=
  FPControl.readback (steps ▸ p)

theorem application :
    ∃ t, Scalar.EveryFirst step Nu.nuValid Nu.atReturn 12245 Strict.nuStart t ∧
      t.v[0]! = 0x3ea54461706c938b ∧ t.fpsr=16 ∧
      (∃ d, Arm.unpack64 t.v[0]! = some d ∧ |(d.real : ℝ)-FKS2Numerics.v1.nuAsympE30| ≤ (1:ℝ)/10^15) ∧
      (63376:ℝ)/10^11 < FKS2Numerics.v1.nuAsympE30 ∧ FKS2Numerics.v1.nuAsympE30 ≤ (6339:ℝ)/10^10 := by
  obtain ⟨t,first⟩ := Nu.firstReturn
  have p := steps.symm ▸ transfer first
  exact ⟨t,p,(read_result p).2⟩

end OriginalClosure.FPControl.Raw
