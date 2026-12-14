import OriginalClosure.ImmediateMove
import OriginalClosure.TinyWorkload

namespace OriginalClosure.ImmediateFloat
open FreshFP SemanticFP

def accepts (w : BitVec 32) : Bool := w &&& 0xffe01fe0#32 == 0x1e601000#32

private def row (raw : Option (BitVec 32)) (old : Option Strict.Op) : Bool :=
  match raw with
  | some w => if accepts w then
      old==some (.setV (w.extractLsb' 0 5).toNat (Strict.expandImm (w.extractLsb' 13 8).toNat))
    else true
  | none => true

set_option maxRecDepth 131072
set_option maxHeartbeats 8000000
theorem image : Scalar.bound (fun i => row (Scalar.wordAt strictNu i)) FPControl.strictCode=true := by
  apply WordTable.bound row
  rw [show FPControl.strictCode=Strict.decodedNu from Strict.checkedDecode]
  decide +kernel

theorem table {i w} (code : Scalar.wordAt strictNu i=some w) (accepted : accepts w=true) :
    FPControl.strictCode[i]?.join=some (.setV (w.extractLsb' 0 5).toNat (Strict.expandImm (w.extractLsb' 13 8).toNat)) := by
  have inside := WordTable.fetched_inside code
  have bound := Scalar.Raw.nu_size
  have idx : i<FPControl.strictCode.size := by change i<(Strict.table strictNu).size; omega
  have entry := Array.getElem?_eq_some_iff.mpr ⟨idx,rfl⟩
  have matchWord := Scalar.bound_at image entry
  simp only [row,code,accepted,ite_true,beq_iff_eq] at matchWord
  simpa [entry] using matchWord

def replaced (choice : Bool) (s : Strict.State) : Option Strict.State :=
  let raw := Scalar.wordAt strictNu ((s.pc-strictNu.textBase).toNat/4)
  if raw.any accepts then tick choice raw s else Scalar.Raw.nu choice s

theorem replaces (choice : Bool) (s : Strict.State) : replaced choice s=Scalar.Raw.nu choice s := by
  let i := (s.pc-strictNu.textBase).toNat/4
  change (if (Scalar.wordAt strictNu i).any accepts then tick choice (Scalar.wordAt strictNu i) s else _)=_
  cases fetched : Scalar.wordAt strictNu i with
  | none => rfl
  | some w =>
    by_cases yes : accepts w=true
    · simp only [Option.any_some,yes,ite_true]
      have a := table fetched yes
      have current := a
      change Nu.current strictNu FPControl.strictCode s=_ at current
      have mask : w &&& 0xffe01fe0#32=0x1e601000#32 := beq_iff_eq.mp yes
      have raw := (members w).mp mask
      conv_lhs => rw [raw,same_tick]
      rw [Scalar.Raw.nu_eq,FPControl.Raw.same]
      by_cases al : s.pc.toNat%4=0 <;> simp [FPControl.nuStep,current,Scalar.nu_step_eq _ _ Scalar.nu_bound,
        Nu.step,Strict.tick,a,i,al,FPControl.strictCode] at *
    · simp [yes]

def step (choice : Bool) (s : Strict.State) : Option Strict.State :=
  (replaced choice s).orElse fun _ => do
    let w ← Scalar.wordAt strictNu ((s.pc-strictNu.textBase).toNat/4)
    ExactTiny.scalarStep w s

theorem extended (choice : Bool) (s : Strict.State) : step choice s=TinyWorkload.nu choice s := by
  simp only [step,TinyWorkload.nu,replaces]

theorem result (schedule : Nat → Strict.State → Bool) (i : Nat) :
    ∃ t, Scalar.follow step schedule i 12245 Strict.nuStart=some t ∧
      (Arm.unpack64 t.v[0]!).map Arm.Value.real=some RoundThirteen.center ∧ t.fpsr=16 ∧
      |FKS2Numerics.v1.nuAsympE30-(RoundThirteen.center:ℝ)|≤(1:ℝ)/10^15 ∧
      (633809321:ℝ)/10^15<FKS2Numerics.v1.nuAsympE30 ∧ FKS2Numerics.v1.nuAsympE30<(633809324:ℝ)/10^15 := by
  rw [show step=TinyWorkload.nu from funext fun b => funext (extended b)]
  exact TinyWorkload.strict_return schedule i

end OriginalClosure.ImmediateFloat
