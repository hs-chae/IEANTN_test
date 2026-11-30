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
theorem records_partition : records =
  ((records.drop 0).take 32) ++
  ((records.drop 32).take 32) ++
  ((records.drop 64).take 32) ++
  ((records.drop 96).take 32) ++
  ((records.drop 128).take 32) ++
  ((records.drop 160).take 32) ++
  ((records.drop 192).take 32) ++
  ((records.drop 224).take 32) ++
  ((records.drop 256).take 32) ++
  ((records.drop 288).take 32) ++
  ((records.drop 320).take 32) ++
  ((records.drop 352).take 32) ++
  ((records.drop 384).take 32) ++
  ((records.drop 416).take 32) ++
  ((records.drop 448).take 32) ++
  ((records.drop 480).take 32) ++
  ((records.drop 512).take 32) ++
  ((records.drop 544).take 32) ++
  ((records.drop 576).take 32) ++
  ((records.drop 608).take 32) ++
  ((records.drop 640).take 32) ++
  ((records.drop 672).take 32) ++
  ((records.drop 704).take 32) ++
  ((records.drop 736).take 32) ++
  ((records.drop 768).take 32) ++
  ((records.drop 800).take 32) ++
  ((records.drop 832).take 32) ++
  ((records.drop 864).take 32) ++
  ((records.drop 896).take 32) ++
  ((records.drop 928).take 32) ++
  ((records.drop 960).take 32) ++
  ((records.drop 992).take 32) ++
  ((records.drop 1024).take 32) ++
  ((records.drop 1056).take 32) ++
  ((records.drop 1088).take 32) ++
  ((records.drop 1120).take 32) ++
  ((records.drop 1152).take 32) ++
  ((records.drop 1184).take 32) ++
  ((records.drop 1216).take 13) := by
  decide +kernel
#print axioms records_partition
end ButheRepair.FanPomerance.Finite.Data
