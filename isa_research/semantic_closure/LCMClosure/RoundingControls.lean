import LCMClosure.LegacyRounding

namespace LCMClosure.LegacyRounding
set_option maxRecDepth 48000
set_option maxHeartbeats 16000000

/-- Swap the two subtraction operands inside the physically extracted OCaml line.
    The same parser must accept the changed operation, which now computes floor. -/
def repairedBody := RoundingInput.down.set 6 "        Z.sub (Q.to_bigint x) Z.one"
def repairedRule := readRule "RoundDown" "round_down_real" RoundingInput.downBuiltin repairedBody
theorem repaired_source : repairedRule = some ⟨true,.minusOne⟩ := by decide +kernel

theorem corrected_example :
    (repairedRule.map (·.run ((-3:ℚ)/2))) = some (-2) ∧ down ((-3:ℚ)/2) = some 2 := by
  rw [repaired_source,down,down_source]
  decide +kernel

/-- A changed caller selecting the wrong primitive for negative inputs loses
    even truncation on −1/2. Production executes the guarded XML helper. -/
theorem wrong_helper :
    historical .down ((-1:ℚ)/2) = some 1 ∧ towardsZero ((-1:ℚ)/2) = some 0 := by
  rw [historical,down,down_source,guarded]
  decide +kernel

end LCMClosure.LegacyRounding
