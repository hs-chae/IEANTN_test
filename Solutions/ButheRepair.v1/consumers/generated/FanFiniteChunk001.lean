/-
Copyright (c) 2026 Hyunsik Chae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hyunsik Chae
-/
import FanFiniteRecords
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace ButheRepair.FanPomerance.Finite.Data
open ButheRepair.FanPomerance.Finite
theorem words001 : ((records.drop 32).take 32).all (rowOK) = true := by
  decide +kernel
#print axioms words001
theorem prefixes001 : ((records.drop 32).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes001
theorem pairs001 : ((records.drop 32).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs001
end ButheRepair.FanPomerance.Finite.Data
