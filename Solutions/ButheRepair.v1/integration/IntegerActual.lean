/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Bridges.ButheRepair.ToIntegerInput
import ThetaGlobal

/-! Apply the actual source-linked repaired provider to the preserved integer
interface. The broad false all-real statement is not an input. -/
namespace ButheRepair.IntegerActual

theorem theta_upper_integer (finitePsi : ButheNumerics.v1.eq_6_2)
    (globalPsi : Buthe.v1.theorem_2_psi) (table : Buthe.v1.table_1_interval_bounds) :
    ButheIntegerInput.v1.theta_upper_integer := by
  apply IEANTN.Bridges.ButheRepair.theta_upper_integer_of_repair
  · exact fun _ => Global.corrected_195 finitePsi globalPsi table
  · exact ExactFinite.optimum_bracket

end ButheRepair.IntegerActual
