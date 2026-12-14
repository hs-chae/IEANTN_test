import ReturnedControl

namespace RoundThirteen
open FreshFP SemanticFP OriginalClosure
def center : ℚ := 5986159799604107/9444732965739290427392

private theorem exact_decode : (Arm.unpack64 0x3ea54461706c938b).map Arm.Value.real=some center := by
  decide +kernel

/-- The exact rational decoded from the returned D0 turns the existing forward
    error into a 2×10⁻¹⁵-wide enclosure for every permitted execution schedule. -/
theorem scheduled_enclosure (schedule : Nat → Strict.State → Bool) (offset : Nat) :
    ∃ t, Scalar.follow FPControl.nuStep schedule offset 12245 Strict.nuStart=some t ∧
      (Arm.unpack64 t.v[0]!).map Arm.Value.real=some center ∧ t.fpsr=16 ∧
      ((center : ℝ)-1/10^15 ≤ FKS2Numerics.v1.nuAsympE30 ∧ FKS2Numerics.v1.nuAsympE30 ≤ (center : ℝ)+1/10^15) ∧
      (633809321:ℝ)/10^15 < FKS2Numerics.v1.nuAsympE30 ∧ FKS2Numerics.v1.nuAsympE30 < (633809324:ℝ)/10^15 := by
  obtain ⟨t,ran,_,bits,status,⟨d,decoded,err⟩,_,_⟩ := scheduled_return schedule offset
  have val : (Arm.unpack64 t.v[0]!).map Arm.Value.real=some center := bits ▸ exact_decode
  have same := val
  rw [decoded,Option.map_some] at same
  rw [Option.some.inj same,abs_le] at err
  have lo : (633809321:ℝ)/10^15 < (center:ℝ)-1/10^15 := by norm_num [center]
  have hi : (center:ℝ)+1/10^15 < (633809324:ℝ)/10^15 := by norm_num [center]
  exact ⟨t,ran,val,status,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem enclosure_width :
    ((6339:ℚ)/10^10-(63376:ℚ)/10^11)=70000*((center+1/10^15)-(center-1/10^15)) := by decide +kernel

#print axioms scheduled_enclosure
end RoundThirteen
