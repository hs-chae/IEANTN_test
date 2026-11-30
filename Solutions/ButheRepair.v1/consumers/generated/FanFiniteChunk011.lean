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
theorem words011 : ((records.drop 352).take 32).all (rowOK) = true := by
  decide +kernel
#print axioms words011
theorem prefixes011 : ((records.drop 352).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes011
theorem pairs011 : ((records.drop 352).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs011
end ButheRepair.FanPomerance.Finite.Data
