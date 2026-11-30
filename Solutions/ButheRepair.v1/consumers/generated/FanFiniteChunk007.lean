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
theorem words007 : ((records.drop 224).take 32).all (rowOK) = true := by
  decide +kernel
#print axioms words007
theorem prefixes007 : ((records.drop 224).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes007
theorem pairs007 : ((records.drop 224).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs007
end ButheRepair.FanPomerance.Finite.Data
