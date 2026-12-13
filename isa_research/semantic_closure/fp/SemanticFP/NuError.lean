import SemanticFP.Stops
import CompilerValidation.FPBounds

namespace SemanticFP.Nu
open FreshFP Strict Arm
local instance : DecidableEq Arm.Value := fun ⟨s,x⟩ ⟨t,y⟩ =>
  if hs : s = t then if hx : x=y then isTrue (by cases hs; cases hx; rfl)
    else isFalse (fun h => hx (congrArg Arm.Value.magnitude h))
  else isFalse (fun h => hs (congrArg Arm.Value.sign h))

/-- Error for the value actually decoded from the returned D0 of *any* first-hit
reference path at the frozen caller and fuel. The separate existence theorem
discharges that premise. No folded execution is used. -/
theorem return_error {t : State} (p : First nuStep nuValid atReturn 12245 nuStart t) :
    ∃ d, unpack64 t.v[0]! = some d ∧
      |(d.real : ℝ) - FKS2Numerics.v1.nuAsympE30| ≤ (1:ℝ)/10^15 := by
  have hb := (readback p).2.1
  rw [hb]
  let value : Value := ⟨false,FKS2Scalar.q⟩
  refine ⟨value,?_,?_⟩
  · change unpack64 0x3ea54461706c938b =
      some ⟨false,FKS2Scalar.decodeBits FKS2Scalar.outputBits⟩
    decide +kernel
  · change |(FKS2Scalar.q:ℝ) - FKS2Scalar.exactTarget| ≤ (1:ℝ)/10^15
    simpa [FKS2Scalar.E] using CompilerValidation.FPSource.Certified.forward_error

theorem strictNuError :
    ∃ t, First nuStep nuValid atReturn 12245 nuStart t ∧ t.fpsr = 16 ∧
      ∃ d, unpack64 t.v[0]! = some d ∧
        |(d.real : ℝ)-FKS2Numerics.v1.nuAsympE30| ≤ (1:ℝ)/10^15 := by
  obtain ⟨t,p⟩ := firstReturn
  exact ⟨t,p,(readback p).2.2,return_error p⟩

/-- Both comparisons follow from the error of the real value actually obtained
by decoding returned D0. The rational comparisons are kernel reductions. -/
theorem returned_thresholds {t : State} (p : First nuStep nuValid atReturn 12245 nuStart t) :
    (63376:ℝ)/10^11 < FKS2Numerics.v1.nuAsympE30 ∧
    FKS2Numerics.v1.nuAsympE30 ≤ (6339:ℝ)/10^10 := by
  obtain ⟨d,dec,err⟩ := return_error p
  rw [(readback p).2.1] at dec
  have key : unpack64 0x3ea54461706c938b = some ⟨false,FKS2Scalar.q⟩ := by decide +kernel
  rw [key] at dec
  cases dec
  have lower : ((63376:ℚ)/10^11 : ℚ) < FKS2Scalar.q - 1/10^15 := by decide +kernel
  have upper : FKS2Scalar.q + 1/10^15 ≤ ((6339:ℚ)/10^10 : ℚ) := by decide +kernel
  have lr := (Rat.cast_lt (K:=ℝ)).2 lower
  have ur := (Rat.cast_le (K:=ℝ)).2 upper
  push_cast at lr ur
  change |(FKS2Scalar.q:ℝ)-FKS2Numerics.v1.nuAsympE30| ≤ 1/10^15 at err
  rw [abs_le] at err
  constructor <;> linarith

theorem actual_thresholds : (63376:ℝ)/10^11 < FKS2Numerics.v1.nuAsympE30 ∧
    FKS2Numerics.v1.nuAsympE30 ≤ (6339:ℝ)/10^10 :=
  let ⟨_,p⟩ := firstReturn
  returned_thresholds p

end SemanticFP.Nu
