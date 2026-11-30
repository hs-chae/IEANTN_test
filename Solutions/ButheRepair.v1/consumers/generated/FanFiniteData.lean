/-
Copyright (c) 2026 Hyunsik Chae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hyunsik Chae
-/
import FanFinitePartition
import FanFiniteChunk000
import FanFiniteChunk001
import FanFiniteChunk002
import FanFiniteChunk003
import FanFiniteChunk004
import FanFiniteChunk005
import FanFiniteChunk006
import FanFiniteChunk007
import FanFiniteChunk008
import FanFiniteChunk009
import FanFiniteChunk010
import FanFiniteChunk011
import FanFiniteChunk012
import FanFiniteChunk013
import FanFiniteChunk014
import FanFiniteChunk015
import FanFiniteChunk016
import FanFiniteChunk017
import FanFiniteChunk018
import FanFiniteChunk019
import FanFiniteChunk020
import FanFiniteChunk021
import FanFiniteChunk022
import FanFiniteChunk023
import FanFiniteChunk024
import FanFiniteChunk025
import FanFiniteChunk026
import FanFiniteChunk027
import FanFiniteChunk028
import FanFiniteChunk029
import FanFiniteChunk030
import FanFiniteChunk031
import FanFiniteChunk032
import FanFiniteChunk033
import FanFiniteChunk034
import FanFiniteChunk035
import FanFiniteChunk036
import FanFiniteChunk037
import FanFiniteChunk038

namespace ButheRepair.FanPomerance.Finite.Data
open ButheRepair.FanPomerance.Finite

private theorem all_from_partition (f : PrimeWord → Bool)
    (checks : ((records.drop 0).take 32).all f = true ∧
    ((records.drop 32).take 32).all f = true ∧
    ((records.drop 64).take 32).all f = true ∧
    ((records.drop 96).take 32).all f = true ∧
    ((records.drop 128).take 32).all f = true ∧
    ((records.drop 160).take 32).all f = true ∧
    ((records.drop 192).take 32).all f = true ∧
    ((records.drop 224).take 32).all f = true ∧
    ((records.drop 256).take 32).all f = true ∧
    ((records.drop 288).take 32).all f = true ∧
    ((records.drop 320).take 32).all f = true ∧
    ((records.drop 352).take 32).all f = true ∧
    ((records.drop 384).take 32).all f = true ∧
    ((records.drop 416).take 32).all f = true ∧
    ((records.drop 448).take 32).all f = true ∧
    ((records.drop 480).take 32).all f = true ∧
    ((records.drop 512).take 32).all f = true ∧
    ((records.drop 544).take 32).all f = true ∧
    ((records.drop 576).take 32).all f = true ∧
    ((records.drop 608).take 32).all f = true ∧
    ((records.drop 640).take 32).all f = true ∧
    ((records.drop 672).take 32).all f = true ∧
    ((records.drop 704).take 32).all f = true ∧
    ((records.drop 736).take 32).all f = true ∧
    ((records.drop 768).take 32).all f = true ∧
    ((records.drop 800).take 32).all f = true ∧
    ((records.drop 832).take 32).all f = true ∧
    ((records.drop 864).take 32).all f = true ∧
    ((records.drop 896).take 32).all f = true ∧
    ((records.drop 928).take 32).all f = true ∧
    ((records.drop 960).take 32).all f = true ∧
    ((records.drop 992).take 32).all f = true ∧
    ((records.drop 1024).take 32).all f = true ∧
    ((records.drop 1056).take 32).all f = true ∧
    ((records.drop 1088).take 32).all f = true ∧
    ((records.drop 1120).take 32).all f = true ∧
    ((records.drop 1152).take 32).all f = true ∧
    ((records.drop 1184).take 32).all f = true ∧
    ((records.drop 1216).take 13).all f = true) : records.all f = true := by
  rw [records_partition]
  simpa only [List.all_append, Bool.and_eq_true, and_assoc] using checks

theorem words_checked : records.all (rowOK) = true := by
  apply all_from_partition
  exact ⟨words000, ⟨words001, ⟨words002, ⟨words003, ⟨words004, ⟨words005, ⟨words006, ⟨words007, ⟨words008, ⟨words009, ⟨words010, ⟨words011, ⟨words012, ⟨words013, ⟨words014, ⟨words015, ⟨words016, ⟨words017, ⟨words018, ⟨words019, ⟨words020, ⟨words021, ⟨words022, ⟨words023, ⟨words024, ⟨words025, ⟨words026, ⟨words027, ⟨words028, ⟨words029, ⟨words030, ⟨words031, ⟨words032, ⟨words033, ⟨words034, ⟨words035, ⟨words036, ⟨words037, words038⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
#print axioms words_checked

theorem prefixes_checked : records.all (prefixOK records) = true := by
  apply all_from_partition
  exact ⟨prefixes000, ⟨prefixes001, ⟨prefixes002, ⟨prefixes003, ⟨prefixes004, ⟨prefixes005, ⟨prefixes006, ⟨prefixes007, ⟨prefixes008, ⟨prefixes009, ⟨prefixes010, ⟨prefixes011, ⟨prefixes012, ⟨prefixes013, ⟨prefixes014, ⟨prefixes015, ⟨prefixes016, ⟨prefixes017, ⟨prefixes018, ⟨prefixes019, ⟨prefixes020, ⟨prefixes021, ⟨prefixes022, ⟨prefixes023, ⟨prefixes024, ⟨prefixes025, ⟨prefixes026, ⟨prefixes027, ⟨prefixes028, ⟨prefixes029, ⟨prefixes030, ⟨prefixes031, ⟨prefixes032, ⟨prefixes033, ⟨prefixes034, ⟨prefixes035, ⟨prefixes036, ⟨prefixes037, prefixes038⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
#print axioms prefixes_checked

theorem pairs_checked : records.all (selectedOK records) = true := by
  apply all_from_partition
  exact ⟨pairs000, ⟨pairs001, ⟨pairs002, ⟨pairs003, ⟨pairs004, ⟨pairs005, ⟨pairs006, ⟨pairs007, ⟨pairs008, ⟨pairs009, ⟨pairs010, ⟨pairs011, ⟨pairs012, ⟨pairs013, ⟨pairs014, ⟨pairs015, ⟨pairs016, ⟨pairs017, ⟨pairs018, ⟨pairs019, ⟨pairs020, ⟨pairs021, ⟨pairs022, ⟨pairs023, ⟨pairs024, ⟨pairs025, ⟨pairs026, ⟨pairs027, ⟨pairs028, ⟨pairs029, ⟨pairs030, ⟨pairs031, ⟨pairs032, ⟨pairs033, ⟨pairs034, ⟨pairs035, ⟨pairs036, ⟨pairs037, pairs038⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
#print axioms pairs_checked

end ButheRepair.FanPomerance.Finite.Data
