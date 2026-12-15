/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import Mathlib
set_option autoImplicit false
namespace RHFrontier.FapMomentPV

theorem weight_two_cancel (a : Nat) :
    a * 1000000 / 3072000 = 125 * a / 384 := by
  calc
    a * 1000000 / 3072000 = ((125 * a) * 8000) / (384 * 8000) := by
      exact congrArg (fun v : Nat => v / 3072000)
        (show a * 1000000 = (125 * a) * 8000 by ring)
    _ = 125 * a / 384 := Nat.mul_div_mul_right _ _ (by decide)

theorem weight_four_cancel (a : Nat) :
    a * 1000000 / 49152000000 = a / 49152 := by
  exact Nat.mul_div_mul_right a 49152 (by decide : 0 < 1000000)

theorem weight_six_cancel (a : Nat) :
    a * 1000000 / 587202560000000 = a / 587202560 := by
  exact Nat.mul_div_mul_right a 587202560 (by decide : 0 < 1000000)

#print axioms weight_two_cancel
#print axioms weight_four_cancel
#print axioms weight_six_cancel
end RHFrontier.FapMomentPV
