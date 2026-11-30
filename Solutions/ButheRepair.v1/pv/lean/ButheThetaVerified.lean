/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheThetaSource
import ButheThetaTraceAppend
import ScalarHost
import ButheThetaChunk000
import ButheThetaChunk001
import ButheThetaChunk002
import ButheThetaChunk003
import ButheThetaChunk004
import ButheThetaChunk005
import ButheThetaChunk006
import ButheThetaChunk007
import ButheThetaChunk008
import ButheThetaChunk009
import ButheThetaChunk010
import ButheThetaChunk011
import ButheThetaChunk012
import ButheThetaChunk013
import ButheThetaChunk014
import ButheThetaChunk015
import ButheThetaChunk016
import ButheThetaChunk017
import ButheThetaChunk018
import ButheThetaChunk019
import ButheThetaChunk020
import ButheThetaChunk021
import ButheThetaChunk022
import ButheThetaChunk023
import ButheThetaChunk024
import ButheThetaChunk025
import ButheThetaChunk026
import ButheThetaChunk027
import ButheThetaChunk028
import ButheThetaChunk029
import ButheThetaChunk030
import ButheThetaChunk031
import ButheThetaChunk032
import ButheThetaChunk033
import ButheThetaChunk034
import ButheThetaChunk035
import ButheThetaChunk036
import ButheThetaChunk037
import ButheThetaChunk038
import ButheThetaChunk039
import ButheThetaChunk040
import ButheThetaChunk041
import ButheThetaChunk042
import ButheThetaChunk043
import ButheThetaChunk044
import ButheThetaChunk045
import ButheThetaChunk046
import ButheThetaChunk047
import ButheThetaChunk048
import ButheThetaChunk049
import ButheThetaChunk050
import ButheThetaChunk051
import ButheThetaChunk052
import ButheThetaChunk053
import ButheThetaChunk054
import ButheThetaChunk055
import ButheThetaChunk056
import ButheThetaChunk057
import ButheThetaChunk058
import ButheThetaChunk059
import ButheThetaChunk060
import ButheThetaChunk061
import ButheThetaChunk062
import ButheThetaChunk063
import ButheThetaChunk064
import ButheThetaChunk065
import ButheThetaChunk066
import ButheThetaChunk067
import ButheThetaChunk068
import ButheThetaChunk069
import ButheThetaChunk070
import ButheThetaChunk071
import ButheThetaChunk072
import ButheThetaChunk073
import ButheThetaChunk074
import ButheThetaChunk075
import ButheThetaChunk076
import ButheThetaChunk077
import ButheThetaChunk078
import ButheThetaChunk079
import ButheThetaChunk080
import ButheThetaChunk081
import ButheThetaChunk082
import ButheThetaChunk083
import ButheThetaChunk084
import ButheThetaChunk085
import ButheThetaChunk086
import ButheThetaChunk087
import ButheThetaChunk088
import ButheThetaChunk089
import ButheThetaChunk090
import ButheThetaChunk091
import ButheThetaChunk092
import ButheThetaChunk093
import ButheThetaChunk094
import ButheThetaChunk095
import ButheThetaChunk096
import ButheThetaChunk097
import ButheThetaChunk098
import ButheThetaChunk099
import ButheThetaChunk100
import ButheThetaChunk101
import ButheThetaChunk102
import ButheThetaChunk103
import ButheThetaChunk104
import ButheThetaChunk105
import ButheThetaChunk106
import ButheThetaChunk107
import ButheThetaChunk108
import ButheThetaChunk109
import ButheThetaChunk110
import ButheThetaChunk111
import ButheThetaChunk112
import ButheThetaChunk113
import ButheThetaChunk114
import ButheThetaChunk115
import ButheThetaChunk116
import ButheThetaChunk117
import ButheThetaChunk118
import ButheThetaChunk119
import ButheThetaChunk120
import ButheThetaChunk121
import ButheThetaChunk122
import ButheThetaChunk123
import ButheThetaChunk124
import ButheThetaChunk125
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ButheRepair.ThetaPV.Verified
open Execution Model GoldbachDirect RH080Next.ScalarHost

private theorem initial_valid (m : Nat) (hm : 2 ≤ m) (upper : m < 2) :
    passes m (ledger (m-1)) (ledger m) = true := by omega

theorem prefix100 :
    (∀ m, 2 ≤ m → m < 101 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (83728389106,25) = ledger 100 := by
  exact extend (n := 2) (len := 99) (st := (0,0)) (out := (83728389106,25)) (by decide) initial_valid (by rfl) b2

theorem run100 : chunk 99 12994 2 (0,0) = some (83728389106,25) := by
  exact b2

theorem prefix200 :
    (∀ m, 2 ≤ m → m < 201 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (188563503366,46) = ledger 200 := by
  exact extend (n := 101) (len := 100) (st := (83728389106,25)) (out := (188563503366,46)) (by decide) prefix100.1 prefix100.2 b101

theorem run200 : chunk 199 12994 2 (0,0) = some (188563503366,46) := by
  exact chunk_append (a := 99) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (83728389106,25)) (output := (188563503366,46)) run100 b101

theorem prefix300 :
    (∀ m, 2 ≤ m → m < 301 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (277025007814,62) = ledger 300 := by
  exact extend (n := 201) (len := 100) (st := (188563503366,46)) (out := (277025007814,62)) (by decide) prefix200.1 prefix200.2 b201

theorem run300 : chunk 299 12994 2 (0,0) = some (277025007814,62) := by
  exact chunk_append (a := 199) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (188563503366,46)) (output := (277025007814,62)) run200 b201

theorem prefix400 :
    (∀ m, 2 ≤ m → m < 401 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (370733167530,78) = ledger 400 := by
  exact extend (n := 301) (len := 100) (st := (277025007814,62)) (out := (370733167530,78)) (by decide) prefix300.1 prefix300.2 b301

theorem run400 : chunk 399 12994 2 (0,0) = some (370733167530,78) := by
  exact chunk_append (a := 299) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (277025007814,62)) (output := (370733167530,78)) run300 b301

theorem prefix500 :
    (∀ m, 2 ≤ m → m < 501 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (474554436880,95) = ledger 500 := by
  exact extend (n := 401) (len := 100) (st := (370733167530,78)) (out := (474554436880,95)) (by decide) prefix400.1 prefix400.2 b401

theorem run500 : chunk 499 12994 2 (0,0) = some (474554436880,95) := by
  exact chunk_append (a := 399) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (370733167530,78)) (output := (474554436880,95)) run400 b401

theorem prefix600 :
    (∀ m, 2 ≤ m → m < 601 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (562981110882,109) = ledger 600 := by
  exact extend (n := 501) (len := 100) (st := (474554436880,95)) (out := (562981110882,109)) (by decide) prefix500.1 prefix500.2 b501

theorem run600 : chunk 599 12994 2 (0,0) = some (562981110882,109) := by
  exact chunk_append (a := 499) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (474554436880,95)) (output := (562981110882,109)) run500 b501

theorem prefix700 :
    (∀ m, 2 ≤ m → m < 701 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (666468504362,125) = ledger 700 := by
  exact extend (n := 601) (len := 100) (st := (562981110882,109)) (out := (666468504362,125)) (by decide) prefix600.1 prefix600.2 b601

theorem run700 : chunk 699 12994 2 (0,0) = some (666468504362,125) := by
  exact chunk_append (a := 599) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (562981110882,109)) (output := (666468504362,125)) run600 b601

theorem prefix800 :
    (∀ m, 2 ≤ m → m < 801 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (759094649072,139) = ledger 800 := by
  exact extend (n := 701) (len := 100) (st := (666468504362,125)) (out := (759094649072,139)) (by decide) prefix700.1 prefix700.2 b701

theorem run800 : chunk 799 12994 2 (0,0) = some (759094649072,139) := by
  exact chunk_append (a := 699) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (666468504362,125)) (output := (759094649072,139)) run700 b701

theorem prefix900 :
    (∀ m, 2 ≤ m → m < 901 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (860229545260,154) = ledger 900 := by
  exact extend (n := 801) (len := 100) (st := (759094649072,139)) (out := (860229545260,154)) (by decide) prefix800.1 prefix800.2 b801

theorem run900 : chunk 899 12994 2 (0,0) = some (860229545260,154) := by
  exact chunk_append (a := 799) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (759094649072,139)) (output := (860229545260,154)) run800 b801

theorem prefix1000 :
    (∀ m, 2 ≤ m → m < 1001 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (956245250468,168) = ledger 1000 := by
  exact extend (n := 901) (len := 100) (st := (860229545260,154)) (out := (956245250468,168)) (by decide) prefix900.1 prefix900.2 b901

theorem run1000 : chunk 999 12994 2 (0,0) = some (956245250468,168) := by
  exact chunk_append (a := 899) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (860229545260,154)) (output := (956245250468,168)) run900 b901

theorem prefix1008 :
    (∀ m, 2 ≤ m → m < 1009 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (956245250468,168) = ledger 1008 := by
  exact extend (n := 1001) (len := 8) (st := (956245250468,168)) (out := (956245250468,168)) (by decide) prefix1000.1 prefix1000.2 b1001

theorem run1008 : chunk 1007 12994 2 (0,0) = some (956245250468,168) := by
  exact chunk_append (a := 999) (b := 8) (f := 12994) (n := 2) (input := (0,0)) (middle := (956245250468,168)) (output := (956245250468,168)) run1000 b1001

theorem prefix1009 :
    (∀ m, 2 ≤ m → m < 1010 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (963161965386,169) = ledger 1009 := by
  exact extend (n := 1009) (len := 1) (st := (956245250468,168)) (out := (963161965386,169)) (by decide) prefix1008.1 prefix1008.2 b1009

theorem run1009 : chunk 1008 12994 2 (0,0) = some (963161965386,169) := by
  exact chunk_append (a := 1007) (b := 1) (f := 12994) (n := 2) (input := (0,0)) (middle := (956245250468,168)) (output := (963161965386,169)) run1008 b1009

theorem prefix1100 :
    (∀ m, 2 ≤ m → m < 1101 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (1067568700302,184) = ledger 1100 := by
  exact extend (n := 1010) (len := 91) (st := (963161965386,169)) (out := (1067568700302,184)) (by decide) prefix1009.1 prefix1009.2 b1010

theorem run1100 : chunk 1099 12994 2 (0,0) = some (1067568700302,184) := by
  exact chunk_append (a := 1008) (b := 91) (f := 12994) (n := 2) (input := (0,0)) (middle := (963161965386,169)) (output := (1067568700302,184)) run1009 b1010

theorem prefix1200 :
    (∀ m, 2 ≤ m → m < 1201 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (1152117358390,196) = ledger 1200 := by
  exact extend (n := 1101) (len := 100) (st := (1067568700302,184)) (out := (1152117358390,196)) (by decide) prefix1100.1 prefix1100.2 b1101

theorem run1200 : chunk 1199 12994 2 (0,0) = some (1152117358390,196) := by
  exact chunk_append (a := 1099) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (1067568700302,184)) (output := (1152117358390,196)) run1100 b1101

theorem prefix1300 :
    (∀ m, 2 ≤ m → m < 1301 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (1259096141450,211) = ledger 1300 := by
  exact extend (n := 1201) (len := 100) (st := (1152117358390,196)) (out := (1259096141450,211)) (by decide) prefix1200.1 prefix1200.2 b1201

theorem run1300 : chunk 1299 12994 2 (0,0) = some (1259096141450,211) := by
  exact chunk_append (a := 1199) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (1152117358390,196)) (output := (1259096141450,211)) run1200 b1201

theorem prefix1400 :
    (∀ m, 2 ≤ m → m < 1401 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (1338311570858,222) = ledger 1400 := by
  exact extend (n := 1301) (len := 100) (st := (1259096141450,211)) (out := (1338311570858,222)) (by decide) prefix1300.1 prefix1300.2 b1301

theorem run1400 : chunk 1399 12994 2 (0,0) = some (1338311570858,222) := by
  exact chunk_append (a := 1299) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (1259096141450,211)) (output := (1338311570858,222)) run1300 b1301

theorem prefix1422 :
    (∀ m, 2 ≤ m → m < 1423 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (1345562206256,223) = ledger 1422 := by
  exact extend (n := 1401) (len := 22) (st := (1338311570858,222)) (out := (1345562206256,223)) (by decide) prefix1400.1 prefix1400.2 b1401

theorem run1422 : chunk 1421 12994 2 (0,0) = some (1345562206256,223) := by
  exact chunk_append (a := 1399) (b := 22) (f := 12994) (n := 2) (input := (0,0)) (middle := (1338311570858,222)) (output := (1345562206256,223)) run1400 b1401

theorem prefix1423 :
    (∀ m, 2 ≤ m → m < 1424 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (1352822728744,224) = ledger 1423 := by
  exact extend (n := 1423) (len := 1) (st := (1345562206256,223)) (out := (1352822728744,224)) (by decide) prefix1422.1 prefix1422.2 b1423

theorem run1423 : chunk 1422 12994 2 (0,0) = some (1352822728744,224) := by
  exact chunk_append (a := 1421) (b := 1) (f := 12994) (n := 2) (input := (0,0)) (middle := (1345562206256,223)) (output := (1352822728744,224)) run1422 b1423

theorem prefix1426 :
    (∀ m, 2 ≤ m → m < 1427 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (1352822728744,224) = ledger 1426 := by
  exact extend (n := 1424) (len := 3) (st := (1352822728744,224)) (out := (1352822728744,224)) (by decide) prefix1423.1 prefix1423.2 b1424

theorem run1426 : chunk 1425 12994 2 (0,0) = some (1352822728744,224) := by
  exact chunk_append (a := 1422) (b := 3) (f := 12994) (n := 2) (input := (0,0)) (middle := (1352822728744,224)) (output := (1352822728744,224)) run1423 b1424

theorem prefix1427 :
    (∀ m, 2 ≤ m → m < 1428 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (1360086058250,225) = ledger 1427 := by
  exact extend (n := 1427) (len := 1) (st := (1352822728744,224)) (out := (1360086058250,225)) (by decide) prefix1426.1 prefix1426.2 b1427

theorem run1427 : chunk 1426 12994 2 (0,0) = some (1360086058250,225) := by
  exact chunk_append (a := 1425) (b := 1) (f := 12994) (n := 2) (input := (0,0)) (middle := (1352822728744,224)) (output := (1360086058250,225)) run1426 b1427

theorem prefix1500 :
    (∀ m, 2 ≤ m → m < 1501 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (1462141629336,239) = ledger 1500 := by
  exact extend (n := 1428) (len := 73) (st := (1360086058250,225)) (out := (1462141629336,239)) (by decide) prefix1427.1 prefix1427.2 b1428

theorem run1500 : chunk 1499 12994 2 (0,0) = some (1462141629336,239) := by
  exact chunk_append (a := 1426) (b := 73) (f := 12994) (n := 2) (input := (0,0)) (middle := (1360086058250,225)) (output := (1462141629336,239)) run1427 b1428

theorem prefix1600 :
    (∀ m, 2 ≤ m → m < 1601 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (1550334753190,251) = ledger 1600 := by
  exact extend (n := 1501) (len := 100) (st := (1462141629336,239)) (out := (1550334753190,251)) (by decide) prefix1500.1 prefix1500.2 b1501

theorem run1600 : chunk 1599 12994 2 (0,0) = some (1550334753190,251) := by
  exact chunk_append (a := 1499) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (1462141629336,239)) (output := (1550334753190,251)) run1500 b1501

theorem prefix1700 :
    (∀ m, 2 ≤ m → m < 1701 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (1661416528040,266) = ledger 1700 := by
  exact extend (n := 1601) (len := 100) (st := (1550334753190,251)) (out := (1661416528040,266)) (by decide) prefix1600.1 prefix1600.2 b1601

theorem run1700 : chunk 1699 12994 2 (0,0) = some (1661416528040,266) := by
  exact chunk_append (a := 1599) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (1550334753190,251)) (output := (1661416528040,266)) run1600 b1601

theorem prefix1800 :
    (∀ m, 2 ≤ m → m < 1801 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (1751036177606,278) = ledger 1800 := by
  exact extend (n := 1701) (len := 100) (st := (1661416528040,266)) (out := (1751036177606,278)) (by decide) prefix1700.1 prefix1700.2 b1701

theorem run1800 : chunk 1799 12994 2 (0,0) = some (1751036177606,278) := by
  exact chunk_append (a := 1699) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (1661416528040,266)) (output := (1751036177606,278)) run1700 b1701

theorem prefix1900 :
    (∀ m, 2 ≤ m → m < 1901 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (1841326292668,290) = ledger 1900 := by
  exact extend (n := 1801) (len := 100) (st := (1751036177606,278)) (out := (1841326292668,290)) (by decide) prefix1800.1 prefix1800.2 b1801

theorem run1900 : chunk 1899 12994 2 (0,0) = some (1841326292668,290) := by
  exact chunk_append (a := 1799) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (1751036177606,278)) (output := (1841326292668,290)) run1800 b1801

theorem prefix2000 :
    (∀ m, 2 ≤ m → m < 2001 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (1939839170578,303) = ledger 2000 := by
  exact extend (n := 1901) (len := 100) (st := (1841326292668,290)) (out := (1939839170578,303)) (by decide) prefix1900.1 prefix1900.2 b1901

theorem run2000 : chunk 1999 12994 2 (0,0) = some (1939839170578,303) := by
  exact chunk_append (a := 1899) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (1841326292668,290)) (output := (1939839170578,303)) run1900 b1901

theorem prefix2100 :
    (∀ m, 2 ≤ m → m < 2101 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (2046620252322,317) = ledger 2100 := by
  exact extend (n := 2001) (len := 100) (st := (1939839170578,303)) (out := (2046620252322,317)) (by decide) prefix2000.1 prefix2000.2 b2001

theorem run2100 : chunk 2099 12994 2 (0,0) = some (2046620252322,317) := by
  exact chunk_append (a := 1999) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (1939839170578,303)) (output := (2046620252322,317)) run2000 b2001

theorem prefix2200 :
    (∀ m, 2 ≤ m → m < 2201 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (2123304500220,327) = ledger 2200 := by
  exact extend (n := 2101) (len := 100) (st := (2046620252322,317)) (out := (2123304500220,327)) (by decide) prefix2100.1 prefix2100.2 b2101

theorem run2200 : chunk 2199 12994 2 (0,0) = some (2123304500220,327) := by
  exact chunk_append (a := 2099) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (2046620252322,317)) (output := (2123304500220,327)) run2100 b2101

theorem prefix2300 :
    (∀ m, 2 ≤ m → m < 2301 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (2239097159154,342) = ledger 2300 := by
  exact extend (n := 2201) (len := 100) (st := (2123304500220,327)) (out := (2239097159154,342)) (by decide) prefix2200.1 prefix2200.2 b2201

theorem run2300 : chunk 2299 12994 2 (0,0) = some (2239097159154,342) := by
  exact chunk_append (a := 2199) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (2123304500220,327)) (output := (2239097159154,342)) run2200 b2201

theorem prefix2400 :
    (∀ m, 2 ≤ m → m < 2401 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (2355584312802,357) = ledger 2400 := by
  exact extend (n := 2301) (len := 100) (st := (2239097159154,342)) (out := (2355584312802,357)) (by decide) prefix2300.1 prefix2300.2 b2301

theorem run2400 : chunk 2399 12994 2 (0,0) = some (2355584312802,357) := by
  exact chunk_append (a := 2299) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (2239097159154,342)) (output := (2355584312802,357)) run2300 b2301

theorem prefix2500 :
    (∀ m, 2 ≤ m → m < 2501 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (2433602715622,367) = ledger 2500 := by
  exact extend (n := 2401) (len := 100) (st := (2355584312802,357)) (out := (2433602715622,367)) (by decide) prefix2400.1 prefix2400.2 b2401

theorem run2500 : chunk 2499 12994 2 (0,0) = some (2433602715622,367) := by
  exact chunk_append (a := 2399) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (2355584312802,357)) (output := (2433602715622,367)) run2400 b2401

theorem prefix2600 :
    (∀ m, 2 ≤ m → m < 2601 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (2519887179690,378) = ledger 2600 := by
  exact extend (n := 2501) (len := 100) (st := (2433602715622,367)) (out := (2519887179690,378)) (by decide) prefix2500.1 prefix2500.2 b2501

theorem run2600 : chunk 2599 12994 2 (0,0) = some (2519887179690,378) := by
  exact chunk_append (a := 2499) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (2433602715622,367)) (output := (2519887179690,378)) run2500 b2501

theorem prefix2700 :
    (∀ m, 2 ≤ m → m < 2701 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (2638179427614,393) = ledger 2700 := by
  exact extend (n := 2601) (len := 100) (st := (2519887179690,378)) (out := (2638179427614,393)) (by decide) prefix2600.1 prefix2600.2 b2601

theorem run2700 : chunk 2699 12994 2 (0,0) = some (2638179427614,393) := by
  exact chunk_append (a := 2599) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (2519887179690,378)) (output := (2638179427614,393)) run2600 b2601

theorem prefix2800 :
    (∀ m, 2 ≤ m → m < 2801 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (2749040097320,407) = ledger 2800 := by
  exact extend (n := 2701) (len := 100) (st := (2638179427614,393)) (out := (2749040097320,407)) (by decide) prefix2700.1 prefix2700.2 b2701

theorem run2800 : chunk 2799 12994 2 (0,0) = some (2749040097320,407) := by
  exact chunk_append (a := 2699) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (2638179427614,393)) (output := (2749040097320,407)) run2700 b2701

theorem prefix2900 :
    (∀ m, 2 ≤ m → m < 2901 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (2844489101188,419) = ledger 2900 := by
  exact extend (n := 2801) (len := 100) (st := (2749040097320,407)) (out := (2844489101188,419)) (by decide) prefix2800.1 prefix2800.2 b2801

theorem run2900 : chunk 2899 12994 2 (0,0) = some (2844489101188,419) := by
  exact chunk_append (a := 2799) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (2749040097320,407)) (output := (2844489101188,419)) run2800 b2801

theorem prefix3000 :
    (∀ m, 2 ≤ m → m < 3001 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (2932359166866,430) = ledger 3000 := by
  exact extend (n := 2901) (len := 100) (st := (2844489101188,419)) (out := (2932359166866,430)) (by decide) prefix2900.1 prefix2900.2 b2901

theorem run3000 : chunk 2999 12994 2 (0,0) = some (2932359166866,430) := by
  exact chunk_append (a := 2899) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (2844489101188,419)) (output := (2932359166866,430)) run2900 b2901

theorem prefix3100 :
    (∀ m, 2 ≤ m → m < 3101 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (3028620289162,442) = ledger 3100 := by
  exact extend (n := 3001) (len := 100) (st := (2932359166866,430)) (out := (3028620289162,442)) (by decide) prefix3000.1 prefix3000.2 b3001

theorem run3100 : chunk 3099 12994 2 (0,0) = some (3028620289162,442) := by
  exact chunk_append (a := 2999) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (2932359166866,430)) (output := (3028620289162,442)) run3000 b3001

theorem prefix3200 :
    (∀ m, 2 ≤ m → m < 3201 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (3109185406476,452) = ledger 3200 := by
  exact extend (n := 3101) (len := 100) (st := (3028620289162,442)) (out := (3109185406476,452)) (by decide) prefix3100.1 prefix3100.2 b3101

theorem run3200 : chunk 3199 12994 2 (0,0) = some (3109185406476,452) := by
  exact chunk_append (a := 3099) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (3028620289162,442)) (output := (3109185406476,452)) run3100 b3101

theorem prefix3300 :
    (∀ m, 2 ≤ m → m < 3301 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (3198110556388,463) = ledger 3300 := by
  exact extend (n := 3201) (len := 100) (st := (3109185406476,452)) (out := (3198110556388,463)) (by decide) prefix3200.1 prefix3200.2 b3201

theorem run3300 : chunk 3299 12994 2 (0,0) = some (3198110556388,463) := by
  exact chunk_append (a := 3199) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (3109185406476,452)) (output := (3198110556388,463)) run3200 b3201

theorem prefix3400 :
    (∀ m, 2 ≤ m → m < 3401 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (3319832967396,478) = ledger 3400 := by
  exact extend (n := 3301) (len := 100) (st := (3198110556388,463)) (out := (3319832967396,478)) (by decide) prefix3300.1 prefix3300.2 b3301

theorem run3400 : chunk 3399 12994 2 (0,0) = some (3319832967396,478) := by
  exact chunk_append (a := 3299) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (3198110556388,463)) (output := (3319832967396,478)) run3300 b3301

theorem prefix3500 :
    (∀ m, 2 ≤ m → m < 3501 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (3409457132226,489) = ledger 3500 := by
  exact extend (n := 3401) (len := 100) (st := (3319832967396,478)) (out := (3409457132226,489)) (by decide) prefix3400.1 prefix3400.2 b3401

theorem run3500 : chunk 3499 12994 2 (0,0) = some (3409457132226,489) := by
  exact chunk_append (a := 3399) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (3319832967396,478)) (output := (3409457132226,489)) run3400 b3401

theorem prefix3600 :
    (∀ m, 2 ≤ m → m < 3601 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (3523899251562,503) = ledger 3600 := by
  exact extend (n := 3501) (len := 100) (st := (3409457132226,489)) (out := (3523899251562,503)) (by decide) prefix3500.1 prefix3500.2 b3501

theorem run3600 : chunk 3599 12994 2 (0,0) = some (3523899251562,503) := by
  exact chunk_append (a := 3499) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (3409457132226,489)) (output := (3523899251562,503)) run3500 b3501

theorem prefix3700 :
    (∀ m, 2 ≤ m → m < 3701 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (3630528084632,516) = ledger 3700 := by
  exact extend (n := 3601) (len := 100) (st := (3523899251562,503)) (out := (3630528084632,516)) (by decide) prefix3600.1 prefix3600.2 b3601

theorem run3700 : chunk 3699 12994 2 (0,0) = some (3630528084632,516) := by
  exact chunk_append (a := 3599) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (3523899251562,503)) (output := (3630528084632,516)) run3600 b3601

theorem prefix3800 :
    (∀ m, 2 ≤ m → m < 3801 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (3729280202148,528) = ledger 3800 := by
  exact extend (n := 3701) (len := 100) (st := (3630528084632,516)) (out := (3729280202148,528)) (by decide) prefix3700.1 prefix3700.2 b3701

theorem run3800 : chunk 3799 12994 2 (0,0) = some (3729280202148,528) := by
  exact chunk_append (a := 3699) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (3630528084632,516)) (output := (3729280202148,528)) run3700 b3701

theorem prefix3900 :
    (∀ m, 2 ≤ m → m < 3901 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (3820091723682,539) = ledger 3900 := by
  exact extend (n := 3801) (len := 100) (st := (3729280202148,528)) (out := (3820091723682,539)) (by decide) prefix3800.1 prefix3800.2 b3801

theorem run3900 : chunk 3899 12994 2 (0,0) = some (3820091723682,539) := by
  exact chunk_append (a := 3799) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (3729280202148,528)) (output := (3820091723682,539)) run3800 b3801

theorem prefix4000 :
    (∀ m, 2 ≤ m → m < 4001 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (3911145339674,550) = ledger 4000 := by
  exact extend (n := 3901) (len := 100) (st := (3820091723682,539)) (out := (3911145339674,550)) (by decide) prefix3900.1 prefix3900.2 b3901

theorem run4000 : chunk 3999 12994 2 (0,0) = some (3911145339674,550) := by
  exact chunk_append (a := 3899) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (3820091723682,539)) (output := (3911145339674,550)) run3900 b3901

theorem prefix4100 :
    (∀ m, 2 ≤ m → m < 4101 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (4035725342586,565) = ledger 4100 := by
  exact extend (n := 4001) (len := 100) (st := (3911145339674,550)) (out := (4035725342586,565)) (by decide) prefix4000.1 prefix4000.2 b4001

theorem run4100 : chunk 4099 12994 2 (0,0) = some (4035725342586,565) := by
  exact chunk_append (a := 3999) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (3911145339674,550)) (output := (4035725342586,565)) run4000 b4001

theorem prefix4200 :
    (∀ m, 2 ≤ m → m < 4201 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (4110687341566,574) = ledger 4200 := by
  exact extend (n := 4101) (len := 100) (st := (4035725342586,565)) (out := (4110687341566,574)) (by decide) prefix4100.1 prefix4100.2 b4101

theorem run4200 : chunk 4199 12994 2 (0,0) = some (4110687341566,574) := by
  exact chunk_append (a := 4099) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (4035725342586,565)) (output := (4110687341566,574)) run4100 b4101

theorem prefix4300 :
    (∀ m, 2 ≤ m → m < 4301 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (4244356593832,590) = ledger 4300 := by
  exact extend (n := 4201) (len := 100) (st := (4110687341566,574)) (out := (4244356593832,590)) (by decide) prefix4200.1 prefix4200.2 b4201

theorem run4300 : chunk 4299 12994 2 (0,0) = some (4244356593832,590) := by
  exact chunk_append (a := 4199) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (4110687341566,574)) (output := (4244356593832,590)) run4200 b4201

theorem prefix4400 :
    (∀ m, 2 ≤ m → m < 4401 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (4319776909736,599) = ledger 4400 := by
  exact extend (n := 4301) (len := 100) (st := (4244356593832,590)) (out := (4319776909736,599)) (by decide) prefix4300.1 prefix4300.2 b4301

theorem run4400 : chunk 4399 12994 2 (0,0) = some (4319776909736,599) := by
  exact chunk_append (a := 4299) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (4244356593832,590)) (output := (4319776909736,599)) run4300 b4301

theorem prefix4500 :
    (∀ m, 2 ≤ m → m < 4501 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (4412188242878,610) = ledger 4500 := by
  exact extend (n := 4401) (len := 100) (st := (4319776909736,599)) (out := (4412188242878,610)) (by decide) prefix4400.1 prefix4400.2 b4401

theorem run4500 : chunk 4499 12994 2 (0,0) = some (4412188242878,610) := by
  exact chunk_append (a := 4399) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (4319776909736,599)) (output := (4412188242878,610)) run4400 b4401

theorem prefix4600 :
    (∀ m, 2 ≤ m → m < 4601 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (4513256841932,622) = ledger 4600 := by
  exact extend (n := 4501) (len := 100) (st := (4412188242878,610)) (out := (4513256841932,622)) (by decide) prefix4500.1 prefix4500.2 b4501

theorem run4600 : chunk 4599 12994 2 (0,0) = some (4513256841932,622) := by
  exact chunk_append (a := 4499) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (4412188242878,610)) (output := (4513256841932,622)) run4500 b4501

theorem prefix4700 :
    (∀ m, 2 ≤ m → m < 4701 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (4614593446574,634) = ledger 4700 := by
  exact extend (n := 4601) (len := 100) (st := (4513256841932,622)) (out := (4614593446574,634)) (by decide) prefix4600.1 prefix4600.2 b4601

theorem run4700 : chunk 4699 12994 2 (0,0) = some (4614593446574,634) := by
  exact chunk_append (a := 4599) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (4513256841932,622)) (output := (4614593446574,634)) run4600 b4601

theorem prefix4800 :
    (∀ m, 2 ≤ m → m < 4801 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (4716198697062,646) = ledger 4800 := by
  exact extend (n := 4701) (len := 100) (st := (4614593446574,634)) (out := (4716198697062,646)) (by decide) prefix4700.1 prefix4700.2 b4701

theorem run4800 : chunk 4799 12994 2 (0,0) = some (4716198697062,646) := by
  exact chunk_append (a := 4699) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (4614593446574,634)) (output := (4716198697062,646)) run4700 b4701

theorem prefix4900 :
    (∀ m, 2 ≤ m → m < 4901 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (4784084149372,654) = ledger 4900 := by
  exact extend (n := 4801) (len := 100) (st := (4716198697062,646)) (out := (4784084149372,654)) (by decide) prefix4800.1 prefix4800.2 b4801

theorem run4900 : chunk 4899 12994 2 (0,0) = some (4784084149372,654) := by
  exact chunk_append (a := 4799) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (4716198697062,646)) (output := (4784084149372,654)) run4800 b4801

theorem prefix5000 :
    (∀ m, 2 ≤ m → m < 5001 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (4911695276364,669) = ledger 5000 := by
  exact extend (n := 4901) (len := 100) (st := (4784084149372,654)) (out := (4911695276364,669)) (by decide) prefix4900.1 prefix4900.2 b4901

theorem run5000 : chunk 4999 12994 2 (0,0) = some (4911695276364,669) := by
  exact chunk_append (a := 4899) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (4784084149372,654)) (output := (4911695276364,669)) run4900 b4901

theorem prefix5100 :
    (∀ m, 2 ≤ m → m < 5101 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (5014012828214,681) = ledger 5100 := by
  exact extend (n := 5001) (len := 100) (st := (4911695276364,669)) (out := (5014012828214,681)) (by decide) prefix5000.1 prefix5000.2 b5001

theorem run5100 : chunk 5099 12994 2 (0,0) = some (5014012828214,681) := by
  exact chunk_append (a := 4999) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (4911695276364,669)) (output := (5014012828214,681)) run5000 b5001

theorem prefix5200 :
    (∀ m, 2 ≤ m → m < 5201 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (5108025514962,692) = ledger 5200 := by
  exact extend (n := 5101) (len := 100) (st := (5014012828214,681)) (out := (5108025514962,692)) (by decide) prefix5100.1 prefix5100.2 b5101

theorem run5200 : chunk 5199 12994 2 (0,0) = some (5108025514962,692) := by
  exact chunk_append (a := 5099) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (5014012828214,681)) (output := (5108025514962,692)) run5100 b5101

theorem prefix5300 :
    (∀ m, 2 ≤ m → m < 5301 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (5193690541200,702) = ledger 5300 := by
  exact extend (n := 5201) (len := 100) (st := (5108025514962,692)) (out := (5193690541200,702)) (by decide) prefix5200.1 prefix5200.2 b5201

theorem run5300 : chunk 5299 12994 2 (0,0) = some (5193690541200,702) := by
  exact chunk_append (a := 5199) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (5108025514962,692)) (output := (5193690541200,702)) run5200 b5201

theorem prefix5400 :
    (∀ m, 2 ≤ m → m < 5401 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (5279543717410,712) = ledger 5400 := by
  exact extend (n := 5301) (len := 100) (st := (5193690541200,702)) (out := (5279543717410,712)) (by decide) prefix5300.1 prefix5300.2 b5301

theorem run5400 : chunk 5399 12994 2 (0,0) = some (5279543717410,712) := by
  exact chunk_append (a := 5299) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (5193690541200,702)) (output := (5279543717410,712)) run5300 b5301

theorem prefix5500 :
    (∀ m, 2 ≤ m → m < 5501 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (5391372155648,725) = ledger 5500 := by
  exact extend (n := 5401) (len := 100) (st := (5279543717410,712)) (out := (5391372155648,725)) (by decide) prefix5400.1 prefix5400.2 b5401

theorem run5500 : chunk 5499 12994 2 (0,0) = some (5391372155648,725) := by
  exact chunk_append (a := 5399) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (5279543717410,712)) (output := (5391372155648,725)) run5400 b5401

theorem prefix5600 :
    (∀ m, 2 ≤ m → m < 5601 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (5503432856424,738) = ledger 5600 := by
  exact extend (n := 5501) (len := 100) (st := (5391372155648,725)) (out := (5503432856424,738)) (by decide) prefix5500.1 prefix5500.2 b5501

theorem run5600 : chunk 5599 12994 2 (0,0) = some (5503432856424,738) := by
  exact chunk_append (a := 5499) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (5391372155648,725)) (output := (5503432856424,738)) run5500 b5501

theorem prefix5700 :
    (∀ m, 2 ≤ m → m < 5701 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (5607124099694,750) = ledger 5700 := by
  exact extend (n := 5601) (len := 100) (st := (5503432856424,738)) (out := (5607124099694,750)) (by decide) prefix5600.1 prefix5600.2 b5601

theorem run5700 : chunk 5699 12994 2 (0,0) = some (5607124099694,750) := by
  exact chunk_append (a := 5599) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (5503432856424,738)) (output := (5607124099694,750)) run5600 b5601

theorem prefix5800 :
    (∀ m, 2 ≤ m → m < 5801 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (5693685166800,760) = ledger 5800 := by
  exact extend (n := 5701) (len := 100) (st := (5607124099694,750)) (out := (5693685166800,760)) (by decide) prefix5700.1 prefix5700.2 b5701

theorem run5800 : chunk 5799 12994 2 (0,0) = some (5693685166800,760) := by
  exact chunk_append (a := 5699) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (5607124099694,750)) (output := (5693685166800,760)) run5700 b5701

theorem prefix5900 :
    (∀ m, 2 ≤ m → m < 5901 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (5832465644596,776) = ledger 5900 := by
  exact extend (n := 5801) (len := 100) (st := (5693685166800,760)) (out := (5832465644596,776)) (by decide) prefix5800.1 prefix5800.2 b5801

theorem run5900 : chunk 5899 12994 2 (0,0) = some (5832465644596,776) := by
  exact chunk_append (a := 5799) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (5693685166800,760)) (output := (5832465644596,776)) run5800 b5801

theorem prefix6000 :
    (∀ m, 2 ≤ m → m < 6001 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (5893297366858,783) = ledger 6000 := by
  exact extend (n := 5901) (len := 100) (st := (5832465644596,776)) (out := (5893297366858,783)) (by decide) prefix5900.1 prefix5900.2 b5901

theorem run6000 : chunk 5999 12994 2 (0,0) = some (5893297366858,783) := by
  exact chunk_append (a := 5899) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (5832465644596,776)) (output := (5893297366858,783)) run5900 b5901

theorem prefix6100 :
    (∀ m, 2 ≤ m → m < 6101 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (5997795303746,795) = ledger 6100 := by
  exact extend (n := 6001) (len := 100) (st := (5893297366858,783)) (out := (5997795303746,795)) (by decide) prefix6000.1 prefix6000.2 b6001

theorem run6100 : chunk 6099 12994 2 (0,0) = some (5997795303746,795) := by
  exact chunk_append (a := 5999) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (5893297366858,783)) (output := (5997795303746,795)) run6000 b6001

theorem prefix6200 :
    (∀ m, 2 ≤ m → m < 6201 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (6093757377866,806) = ledger 6200 := by
  exact extend (n := 6101) (len := 100) (st := (5997795303746,795)) (out := (6093757377866,806)) (by decide) prefix6100.1 prefix6100.2 b6101

theorem run6200 : chunk 6199 12994 2 (0,0) = some (6093757377866,806) := by
  exact chunk_append (a := 6099) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (5997795303746,795)) (output := (6093757377866,806)) run6100 b6101

theorem prefix6300 :
    (∀ m, 2 ≤ m → m < 6301 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (6207381764904,819) = ledger 6300 := by
  exact extend (n := 6201) (len := 100) (st := (6093757377866,806)) (out := (6207381764904,819)) (by decide) prefix6200.1 prefix6200.2 b6201

theorem run6300 : chunk 6299 12994 2 (0,0) = some (6207381764904,819) := by
  exact chunk_append (a := 6199) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (6093757377866,806)) (output := (6207381764904,819)) run6200 b6201

theorem prefix6400 :
    (∀ m, 2 ≤ m → m < 6401 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (6338723033156,834) = ledger 6400 := by
  exact extend (n := 6301) (len := 100) (st := (6207381764904,819)) (out := (6338723033156,834)) (by decide) prefix6300.1 prefix6300.2 b6301

theorem run6400 : chunk 6399 12994 2 (0,0) = some (6338723033156,834) := by
  exact chunk_append (a := 6299) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (6207381764904,819)) (output := (6338723033156,834)) run6300 b6301

theorem prefix6500 :
    (∀ m, 2 ≤ m → m < 6501 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (6408907268936,842) = ledger 6500 := by
  exact extend (n := 6401) (len := 100) (st := (6338723033156,834)) (out := (6408907268936,842)) (by decide) prefix6400.1 prefix6400.2 b6401

theorem run6500 : chunk 6499 12994 2 (0,0) = some (6408907268936,842) := by
  exact chunk_append (a := 6399) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (6338723033156,834)) (output := (6408907268936,842)) run6400 b6401

theorem prefix6600 :
    (∀ m, 2 ≤ m → m < 6601 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (6505583563666,853) = ledger 6600 := by
  exact extend (n := 6501) (len := 100) (st := (6408907268936,842)) (out := (6505583563666,853)) (by decide) prefix6500.1 prefix6500.2 b6501

theorem run6600 : chunk 6599 12994 2 (0,0) = some (6505583563666,853) := by
  exact chunk_append (a := 6499) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (6408907268936,842)) (output := (6505583563666,853)) run6500 b6501

theorem prefix6700 :
    (∀ m, 2 ≤ m → m < 6701 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (6593617421524,863) = ledger 6700 := by
  exact extend (n := 6601) (len := 100) (st := (6505583563666,853)) (out := (6593617421524,863)) (by decide) prefix6600.1 prefix6600.2 b6601

theorem run6700 : chunk 6699 12994 2 (0,0) = some (6593617421524,863) := by
  exact chunk_append (a := 6599) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (6505583563666,853)) (output := (6593617421524,863)) run6600 b6601

theorem prefix6800 :
    (∀ m, 2 ≤ m → m < 6801 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (6699420402430,875) = ledger 6800 := by
  exact extend (n := 6701) (len := 100) (st := (6593617421524,863)) (out := (6699420402430,875)) (by decide) prefix6700.1 prefix6700.2 b6701

theorem run6800 : chunk 6799 12994 2 (0,0) = some (6699420402430,875) := by
  exact chunk_append (a := 6699) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (6593617421524,863)) (output := (6699420402430,875)) run6700 b6701

theorem prefix6900 :
    (∀ m, 2 ≤ m → m < 6901 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (6805404062406,887) = ledger 6900 := by
  exact extend (n := 6801) (len := 100) (st := (6699420402430,875)) (out := (6805404062406,887)) (by decide) prefix6800.1 prefix6800.2 b6801

theorem run6900 : chunk 6899 12994 2 (0,0) = some (6805404062406,887) := by
  exact chunk_append (a := 6799) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (6699420402430,875)) (output := (6805404062406,887)) run6800 b6801

theorem prefix7000 :
    (∀ m, 2 ≤ m → m < 7001 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (6920420923920,900) = ledger 7000 := by
  exact extend (n := 6901) (len := 100) (st := (6805404062406,887)) (out := (6920420923920,900)) (by decide) prefix6900.1 prefix6900.2 b6901

theorem run7000 : chunk 6999 12994 2 (0,0) = some (6920420923920,900) := by
  exact chunk_append (a := 6899) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (6805404062406,887)) (output := (6920420923920,900)) run6900 b6901

theorem prefix7100 :
    (∀ m, 2 ≤ m → m < 7101 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (7000153291470,909) = ledger 7100 := by
  exact extend (n := 7001) (len := 100) (st := (6920420923920,900)) (out := (7000153291470,909)) (by decide) prefix7000.1 prefix7000.2 b7001

theorem run7100 : chunk 7099 12994 2 (0,0) = some (7000153291470,909) := by
  exact chunk_append (a := 6999) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (6920420923920,900)) (output := (7000153291470,909)) run7000 b7001

theorem prefix7200 :
    (∀ m, 2 ≤ m → m < 7201 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (7088895717406,919) = ledger 7200 := by
  exact extend (n := 7101) (len := 100) (st := (7000153291470,909)) (out := (7088895717406,919)) (by decide) prefix7100.1 prefix7100.2 b7101

theorem run7200 : chunk 7199 12994 2 (0,0) = some (7088895717406,919) := by
  exact chunk_append (a := 7099) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (7000153291470,909)) (output := (7088895717406,919)) run7100 b7101

theorem prefix7300 :
    (∀ m, 2 ≤ m → m < 7301 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (7186656637694,930) = ledger 7300 := by
  exact extend (n := 7201) (len := 100) (st := (7088895717406,919)) (out := (7186656637694,930)) (by decide) prefix7200.1 prefix7200.2 b7201

theorem run7300 : chunk 7299 12994 2 (0,0) = some (7186656637694,930) := by
  exact chunk_append (a := 7199) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (7088895717406,919)) (output := (7186656637694,930)) run7200 b7201

theorem prefix7400 :
    (∀ m, 2 ≤ m → m < 7401 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (7266766833048,939) = ledger 7400 := by
  exact extend (n := 7301) (len := 100) (st := (7186656637694,930)) (out := (7266766833048,939)) (by decide) prefix7300.1 prefix7300.2 b7301

theorem run7400 : chunk 7399 12994 2 (0,0) = some (7266766833048,939) := by
  exact chunk_append (a := 7299) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (7186656637694,930)) (output := (7266766833048,939)) run7300 b7301

theorem prefix7500 :
    (∀ m, 2 ≤ m → m < 7501 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (7364857303272,950) = ledger 7500 := by
  exact extend (n := 7401) (len := 100) (st := (7266766833048,939)) (out := (7364857303272,950)) (by decide) prefix7400.1 prefix7400.2 b7401

theorem run7500 : chunk 7499 12994 2 (0,0) = some (7364857303272,950) := by
  exact chunk_append (a := 7399) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (7266766833048,939)) (output := (7364857303272,950)) run7400 b7401

theorem prefix7600 :
    (∀ m, 2 ≤ m → m < 7601 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (7498801125994,965) = ledger 7600 := by
  exact extend (n := 7501) (len := 100) (st := (7364857303272,950)) (out := (7498801125994,965)) (by decide) prefix7500.1 prefix7500.2 b7501

theorem run7600 : chunk 7599 12994 2 (0,0) = some (7498801125994,965) := by
  exact chunk_append (a := 7499) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (7364857303272,950)) (output := (7498801125994,965)) run7500 b7501

theorem prefix7700 :
    (∀ m, 2 ≤ m → m < 7701 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (7606118654430,977) = ledger 7700 := by
  exact extend (n := 7601) (len := 100) (st := (7498801125994,965)) (out := (7606118654430,977)) (by decide) prefix7600.1 prefix7600.2 b7601

theorem run7700 : chunk 7699 12994 2 (0,0) = some (7606118654430,977) := by
  exact chunk_append (a := 7599) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (7498801125994,965)) (output := (7606118654430,977)) run7600 b7601

theorem prefix7800 :
    (∀ m, 2 ≤ m → m < 7801 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (7695668163238,987) = ledger 7800 := by
  exact extend (n := 7701) (len := 100) (st := (7606118654430,977)) (out := (7695668163238,987)) (by decide) prefix7700.1 prefix7700.2 b7701

theorem run7800 : chunk 7799 12994 2 (0,0) = some (7695668163238,987) := by
  exact chunk_append (a := 7699) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (7606118654430,977)) (output := (7695668163238,987)) run7700 b7701

theorem prefix7900 :
    (∀ m, 2 ≤ m → m < 7901 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (7785356153052,997) = ledger 7900 := by
  exact extend (n := 7801) (len := 100) (st := (7695668163238,987)) (out := (7785356153052,997)) (by decide) prefix7800.1 prefix7800.2 b7801

theorem run7900 : chunk 7899 12994 2 (0,0) = some (7785356153052,997) := by
  exact chunk_append (a := 7799) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (7695668163238,987)) (output := (7785356153052,997)) run7800 b7801

theorem prefix8000 :
    (∀ m, 2 ≤ m → m < 8001 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (7875150264306,1007) = ledger 8000 := by
  exact extend (n := 7901) (len := 100) (st := (7785356153052,997)) (out := (7875150264306,1007)) (by decide) prefix7900.1 prefix7900.2 b7901

theorem run8000 : chunk 7999 12994 2 (0,0) = some (7875150264306,1007) := by
  exact chunk_append (a := 7899) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (7785356153052,997)) (output := (7875150264306,1007)) run7900 b7901

theorem prefix8100 :
    (∀ m, 2 ≤ m → m < 8101 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (7974084963158,1018) = ledger 8100 := by
  exact extend (n := 8001) (len := 100) (st := (7875150264306,1007)) (out := (7974084963158,1018)) (by decide) prefix8000.1 prefix8000.2 b8001

theorem run8100 : chunk 8099 12994 2 (0,0) = some (7974084963158,1018) := by
  exact chunk_append (a := 7999) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (7875150264306,1007)) (output := (7974084963158,1018)) run8000 b8001

theorem prefix8200 :
    (∀ m, 2 ≤ m → m < 8201 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (8064138698738,1028) = ledger 8200 := by
  exact extend (n := 8101) (len := 100) (st := (7974084963158,1018)) (out := (8064138698738,1028)) (by decide) prefix8100.1 prefix8100.2 b8101

theorem run8200 : chunk 8199 12994 2 (0,0) = some (8064138698738,1028) := by
  exact chunk_append (a := 8099) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (7974084963158,1018)) (output := (8064138698738,1028)) run8100 b8101

theorem prefix8300 :
    (∀ m, 2 ≤ m → m < 8301 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (8190398163646,1042) = ledger 8300 := by
  exact extend (n := 8201) (len := 100) (st := (8064138698738,1028)) (out := (8190398163646,1042)) (by decide) prefix8200.1 prefix8200.2 b8201

theorem run8300 : chunk 8299 12994 2 (0,0) = some (8190398163646,1042) := by
  exact chunk_append (a := 8199) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (8064138698738,1028)) (output := (8190398163646,1042)) run8200 b8201

theorem prefix8400 :
    (∀ m, 2 ≤ m → m < 8401 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (8271673651296,1051) = ledger 8400 := by
  exact extend (n := 8301) (len := 100) (st := (8190398163646,1042)) (out := (8271673651296,1051)) (by decide) prefix8300.1 prefix8300.2 b8301

theorem run8400 : chunk 8399 12994 2 (0,0) = some (8271673651296,1051) := by
  exact chunk_append (a := 8299) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (8190398163646,1042)) (output := (8271673651296,1051)) run8300 b8301

theorem prefix8500 :
    (∀ m, 2 ≤ m → m < 8501 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (8343999535724,1059) = ledger 8500 := by
  exact extend (n := 8401) (len := 100) (st := (8271673651296,1051)) (out := (8343999535724,1059)) (by decide) prefix8400.1 prefix8400.2 b8401

theorem run8500 : chunk 8499 12994 2 (0,0) = some (8343999535724,1059) := by
  exact chunk_append (a := 8399) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (8271673651296,1051)) (output := (8343999535724,1059)) run8400 b8401

theorem prefix8600 :
    (∀ m, 2 ≤ m → m < 8601 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (8452642990704,1071) = ledger 8600 := by
  exact extend (n := 8501) (len := 100) (st := (8343999535724,1059)) (out := (8452642990704,1071)) (by decide) prefix8500.1 prefix8500.2 b8501

theorem run8600 : chunk 8599 12994 2 (0,0) = some (8452642990704,1071) := by
  exact chunk_append (a := 8499) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (8343999535724,1059)) (output := (8452642990704,1071)) run8500 b8501

theorem prefix8700 :
    (∀ m, 2 ≤ m → m < 8701 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (8570503216068,1084) = ledger 8700 := by
  exact extend (n := 8601) (len := 100) (st := (8452642990704,1071)) (out := (8570503216068,1084)) (by decide) prefix8600.1 prefix8600.2 b8601

theorem run8700 : chunk 8699 12994 2 (0,0) = some (8570503216068,1084) := by
  exact chunk_append (a := 8599) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (8452642990704,1071)) (output := (8570503216068,1084)) run8600 b8601

theorem prefix8800 :
    (∀ m, 2 ≤ m → m < 8801 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (8670339039880,1095) = ledger 8800 := by
  exact extend (n := 8701) (len := 100) (st := (8570503216068,1084)) (out := (8670339039880,1095)) (by decide) prefix8700.1 prefix8700.2 b8701

theorem run8800 : chunk 8799 12994 2 (0,0) = some (8670339039880,1095) := by
  exact chunk_append (a := 8699) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (8570503216068,1084)) (output := (8670339039880,1095)) run8700 b8701

theorem prefix8900 :
    (∀ m, 2 ≤ m → m < 8901 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (8788476969198,1108) = ledger 8900 := by
  exact extend (n := 8801) (len := 100) (st := (8670339039880,1095)) (out := (8788476969198,1108)) (by decide) prefix8800.1 prefix8800.2 b8801

theorem run8900 : chunk 8899 12994 2 (0,0) = some (8788476969198,1108) := by
  exact chunk_append (a := 8799) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (8670339039880,1095)) (output := (8788476969198,1108)) run8800 b8801

theorem prefix9000 :
    (∀ m, 2 ≤ m → m < 9001 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (8870374856840,1117) = ledger 9000 := by
  exact extend (n := 8901) (len := 100) (st := (8788476969198,1108)) (out := (8870374856840,1117)) (by decide) prefix8900.1 prefix8900.2 b8901

theorem run9000 : chunk 8999 12994 2 (0,0) = some (8870374856840,1117) := by
  exact chunk_append (a := 8899) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (8788476969198,1108)) (output := (8870374856840,1117)) run8900 b8901

theorem prefix9100 :
    (∀ m, 2 ≤ m → m < 9101 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (8970575156872,1128) = ledger 9100 := by
  exact extend (n := 9001) (len := 100) (st := (8870374856840,1117)) (out := (8970575156872,1128)) (by decide) prefix9000.1 prefix9000.2 b9001

theorem run9100 : chunk 9099 12994 2 (0,0) = some (8970575156872,1128) := by
  exact chunk_append (a := 8999) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (8870374856840,1117)) (output := (8970575156872,1128)) run9000 b9001

theorem prefix9200 :
    (∀ m, 2 ≤ m → m < 9201 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (9080035170744,1140) = ledger 9200 := by
  exact extend (n := 9101) (len := 100) (st := (8970575156872,1128)) (out := (9080035170744,1140)) (by decide) prefix9100.1 prefix9100.2 b9101

theorem run9200 : chunk 9199 12994 2 (0,0) = some (9080035170744,1140) := by
  exact chunk_append (a := 9099) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (8970575156872,1128)) (output := (9080035170744,1140)) run9100 b9101

theorem prefix9300 :
    (∀ m, 2 ≤ m → m < 9301 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (9180489223004,1151) = ledger 9300 := by
  exact extend (n := 9201) (len := 100) (st := (9080035170744,1140)) (out := (9180489223004,1151)) (by decide) prefix9200.1 prefix9200.2 b9201

theorem run9300 : chunk 9299 12994 2 (0,0) = some (9180489223004,1151) := by
  exact chunk_append (a := 9199) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (9080035170744,1140)) (output := (9180489223004,1151)) run9200 b9201

theorem prefix9400 :
    (∀ m, 2 ≤ m → m < 9401 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (9281064582870,1162) = ledger 9400 := by
  exact extend (n := 9301) (len := 100) (st := (9180489223004,1151)) (out := (9281064582870,1162)) (by decide) prefix9300.1 prefix9300.2 b9301

theorem run9400 : chunk 9399 12994 2 (0,0) = some (9281064582870,1162) := by
  exact chunk_append (a := 9299) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (9180489223004,1151)) (output := (9281064582870,1162)) run9300 b9301

theorem prefix9500 :
    (∀ m, 2 ≤ m → m < 9501 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (9418368629116,1177) = ledger 9500 := by
  exact extend (n := 9401) (len := 100) (st := (9281064582870,1162)) (out := (9418368629116,1177)) (by decide) prefix9400.1 prefix9400.2 b9401

theorem run9500 : chunk 9499 12994 2 (0,0) = some (9418368629116,1177) := by
  exact chunk_append (a := 9399) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (9281064582870,1162)) (output := (9418368629116,1177)) run9400 b9401

theorem prefix9600 :
    (∀ m, 2 ≤ m → m < 9601 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (9482512292956,1184) = ledger 9600 := by
  exact extend (n := 9501) (len := 100) (st := (9418368629116,1177)) (out := (9482512292956,1184)) (by decide) prefix9500.1 prefix9500.2 b9501

theorem run9600 : chunk 9599 12994 2 (0,0) = some (9482512292956,1184) := by
  exact chunk_append (a := 9499) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (9418368629116,1177)) (output := (9482512292956,1184)) run9500 b9501

theorem prefix9700 :
    (∀ m, 2 ≤ m → m < 9701 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (9601779458182,1197) = ledger 9700 := by
  exact extend (n := 9601) (len := 100) (st := (9482512292956,1184)) (out := (9601779458182,1197)) (by decide) prefix9600.1 prefix9600.2 b9601

theorem run9700 : chunk 9699 12994 2 (0,0) = some (9601779458182,1197) := by
  exact chunk_append (a := 9599) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (9482512292956,1184)) (output := (9601779458182,1197)) run9600 b9601

theorem prefix9800 :
    (∀ m, 2 ≤ m → m < 9801 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (9702819694098,1208) = ledger 9800 := by
  exact extend (n := 9701) (len := 100) (st := (9601779458182,1197)) (out := (9702819694098,1208)) (by decide) prefix9700.1 prefix9700.2 b9701

theorem run9800 : chunk 9799 12994 2 (0,0) = some (9702819694098,1208) := by
  exact chunk_append (a := 9699) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (9601779458182,1197)) (output := (9702819694098,1208)) run9700 b9701

theorem prefix9900 :
    (∀ m, 2 ≤ m → m < 9901 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (9813156276966,1220) = ledger 9900 := by
  exact extend (n := 9801) (len := 100) (st := (9702819694098,1208)) (out := (9813156276966,1220)) (by decide) prefix9800.1 prefix9800.2 b9801

theorem run9900 : chunk 9899 12994 2 (0,0) = some (9813156276966,1220) := by
  exact chunk_append (a := 9799) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (9702819694098,1208)) (output := (9813156276966,1220)) run9800 b9801

theorem prefix10000 :
    (∀ m, 2 ≤ m → m < 10001 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (9895991227520,1229) = ledger 10000 := by
  exact extend (n := 9901) (len := 100) (st := (9813156276966,1220)) (out := (9895991227520,1229)) (by decide) prefix9900.1 prefix9900.2 b9901

theorem run10000 : chunk 9999 12994 2 (0,0) = some (9895991227520,1229) := by
  exact chunk_append (a := 9899) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (9813156276966,1220)) (output := (9895991227520,1229)) run9900 b9901

theorem prefix10100 :
    (∀ m, 2 ≤ m → m < 10101 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (9997369826564,1240) = ledger 10100 := by
  exact extend (n := 10001) (len := 100) (st := (9895991227520,1229)) (out := (9997369826564,1240)) (by decide) prefix10000.1 prefix10000.2 b10001

theorem run10100 : chunk 10099 12994 2 (0,0) = some (9997369826564,1240) := by
  exact chunk_append (a := 9999) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (9895991227520,1229)) (output := (9997369826564,1240)) run10000 b10001

theorem prefix10200 :
    (∀ m, 2 ≤ m → m < 10201 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (10108074502470,1252) = ledger 10200 := by
  exact extend (n := 10101) (len := 100) (st := (9997369826564,1240)) (out := (10108074502470,1252)) (by decide) prefix10100.1 prefix10100.2 b10101

theorem run10200 : chunk 10199 12994 2 (0,0) = some (10108074502470,1252) := by
  exact chunk_append (a := 10099) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (9997369826564,1240)) (output := (10108074502470,1252)) run10100 b10101

theorem prefix10300 :
    (∀ m, 2 ≤ m → m < 10301 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (10200428318452,1262) = ledger 10300 := by
  exact extend (n := 10201) (len := 100) (st := (10108074502470,1252)) (out := (10200428318452,1262)) (by decide) prefix10200.1 prefix10200.2 b10201

theorem run10300 : chunk 10299 12994 2 (0,0) = some (10200428318452,1262) := by
  exact chunk_append (a := 10199) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (10108074502470,1252)) (output := (10200428318452,1262)) run10200 b10201

theorem prefix10400 :
    (∀ m, 2 ≤ m → m < 10401 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (10311355306376,1274) = ledger 10400 := by
  exact extend (n := 10301) (len := 100) (st := (10200428318452,1262)) (out := (10311355306376,1274)) (by decide) prefix10300.1 prefix10300.2 b10301

theorem run10400 : chunk 10399 12994 2 (0,0) = some (10311355306376,1274) := by
  exact chunk_append (a := 10299) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (10200428318452,1262)) (output := (10311355306376,1274)) run10300 b10301

theorem prefix10500 :
    (∀ m, 2 ≤ m → m < 10501 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (10403906888070,1284) = ledger 10500 := by
  exact extend (n := 10401) (len := 100) (st := (10311355306376,1274)) (out := (10403906888070,1284)) (by decide) prefix10400.1 prefix10400.2 b10401

theorem run10500 : chunk 10499 12994 2 (0,0) = some (10403906888070,1284) := by
  exact chunk_append (a := 10399) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (10311355306376,1274)) (output := (10403906888070,1284)) run10400 b10401

theorem prefix10600 :
    (∀ m, 2 ≤ m → m < 10601 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (10478016570056,1292) = ledger 10600 := by
  exact extend (n := 10501) (len := 100) (st := (10403906888070,1284)) (out := (10478016570056,1292)) (by decide) prefix10500.1 prefix10500.2 b10501

theorem run10600 : chunk 10599 12994 2 (0,0) = some (10478016570056,1292) := by
  exact chunk_append (a := 10499) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (10403906888070,1284)) (output := (10478016570056,1292)) run10500 b10501

theorem prefix10700 :
    (∀ m, 2 ≤ m → m < 10701 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (10589290108278,1304) = ledger 10700 := by
  exact extend (n := 10601) (len := 100) (st := (10478016570056,1292)) (out := (10589290108278,1304)) (by decide) prefix10600.1 prefix10600.2 b10601

theorem run10700 : chunk 10699 12994 2 (0,0) = some (10589290108278,1304) := by
  exact chunk_append (a := 10599) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (10478016570056,1292)) (output := (10589290108278,1304)) run10600 b10601

theorem prefix10800 :
    (∀ m, 2 ≤ m → m < 10801 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (10691398125020,1315) = ledger 10800 := by
  exact extend (n := 10701) (len := 100) (st := (10589290108278,1304)) (out := (10691398125020,1315)) (by decide) prefix10700.1 prefix10700.2 b10701

theorem run10800 : chunk 10799 12994 2 (0,0) = some (10691398125020,1315) := by
  exact chunk_append (a := 10699) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (10589290108278,1304)) (output := (10691398125020,1315)) run10700 b10701

theorem prefix10900 :
    (∀ m, 2 ≤ m → m < 10901 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (10784328180170,1325) = ledger 10900 := by
  exact extend (n := 10801) (len := 100) (st := (10691398125020,1315)) (out := (10784328180170,1325)) (by decide) prefix10800.1 prefix10800.2 b10801

theorem run10900 : chunk 10899 12994 2 (0,0) = some (10784328180170,1325) := by
  exact chunk_append (a := 10799) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (10691398125020,1315)) (output := (10784328180170,1325)) run10800 b10801

theorem prefix11000 :
    (∀ m, 2 ≤ m → m < 11001 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (10877341463752,1335) = ledger 11000 := by
  exact extend (n := 10901) (len := 100) (st := (10784328180170,1325)) (out := (10877341463752,1335)) (by decide) prefix10900.1 prefix10900.2 b10901

theorem run11000 : chunk 10999 12994 2 (0,0) = some (10877341463752,1335) := by
  exact chunk_append (a := 10899) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (10784328180170,1325)) (output := (10877341463752,1335)) run10900 b10901

theorem prefix11100 :
    (∀ m, 2 ≤ m → m < 11101 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (10970451974490,1345) = ledger 11100 := by
  exact extend (n := 11001) (len := 100) (st := (10877341463752,1335)) (out := (10970451974490,1345)) (by decide) prefix11000.1 prefix11000.2 b11001

theorem run11100 : chunk 11099 12994 2 (0,0) = some (10970451974490,1345) := by
  exact chunk_append (a := 10999) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (10877341463752,1335)) (output := (10970451974490,1345)) run11000 b11001

theorem prefix11200 :
    (∀ m, 2 ≤ m → m < 11201 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (11072964608402,1356) = ledger 11200 := by
  exact extend (n := 11101) (len := 100) (st := (10970451974490,1345)) (out := (11072964608402,1356)) (by decide) prefix11100.1 prefix11100.2 b11101

theorem run11200 : chunk 11199 12994 2 (0,0) = some (11072964608402,1356) := by
  exact chunk_append (a := 11099) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (10970451974490,1345)) (output := (11072964608402,1356)) run11100 b11101

theorem prefix11300 :
    (∀ m, 2 ≤ m → m < 11301 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (11166254880692,1366) = ledger 11300 := by
  exact extend (n := 11201) (len := 100) (st := (11072964608402,1356)) (out := (11166254880692,1366)) (by decide) prefix11200.1 prefix11200.2 b11201

theorem run11300 : chunk 11299 12994 2 (0,0) = some (11166254880692,1366) := by
  exact chunk_append (a := 11199) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (11072964608402,1356)) (output := (11166254880692,1366)) run11200 b11201

theorem prefix11400 :
    (∀ m, 2 ≤ m → m < 11401 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (11259626862994,1376) = ledger 11400 := by
  exact extend (n := 11301) (len := 100) (st := (11166254880692,1366)) (out := (11259626862994,1376)) (by decide) prefix11300.1 prefix11300.2 b11301

theorem run11400 : chunk 11399 12994 2 (0,0) = some (11259626862994,1376) := by
  exact chunk_append (a := 11299) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (11166254880692,1366)) (output := (11259626862994,1376)) run11300 b11301

theorem prefix11500 :
    (∀ m, 2 ≤ m → m < 11501 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (11362439539196,1387) = ledger 11500 := by
  exact extend (n := 11401) (len := 100) (st := (11259626862994,1376)) (out := (11362439539196,1387)) (by decide) prefix11400.1 prefix11400.2 b11401

theorem run11500 : chunk 11499 12994 2 (0,0) = some (11362439539196,1387) := by
  exact chunk_append (a := 11399) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (11259626862994,1376)) (output := (11362439539196,1387)) run11400 b11401

theorem prefix11600 :
    (∀ m, 2 ≤ m → m < 11601 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (11446634228916,1396) = ledger 11600 := by
  exact extend (n := 11501) (len := 100) (st := (11362439539196,1387)) (out := (11446634228916,1396)) (by decide) prefix11500.1 prefix11500.2 b11501

theorem run11600 : chunk 11599 12994 2 (0,0) = some (11446634228916,1396) := by
  exact chunk_append (a := 11499) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (11362439539196,1387)) (output := (11446634228916,1396)) run11500 b11501

theorem prefix11700 :
    (∀ m, 2 ≤ m → m < 11701 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (11521545042374,1404) = ledger 11700 := by
  exact extend (n := 11601) (len := 100) (st := (11446634228916,1396)) (out := (11521545042374,1404)) (by decide) prefix11600.1 prefix11600.2 b11601

theorem run11700 : chunk 11699 12994 2 (0,0) = some (11521545042374,1404) := by
  exact chunk_append (a := 11599) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (11446634228916,1396)) (output := (11521545042374,1404)) run11600 b11601

theorem prefix11800 :
    (∀ m, 2 ≤ m → m < 11801 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (11605888548834,1413) = ledger 11800 := by
  exact extend (n := 11701) (len := 100) (st := (11521545042374,1404)) (out := (11605888548834,1413)) (by decide) prefix11700.1 prefix11700.2 b11701

theorem run11800 : chunk 11799 12994 2 (0,0) = some (11605888548834,1413) := by
  exact chunk_append (a := 11699) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (11521545042374,1404)) (output := (11605888548834,1413)) run11700 b11701

theorem prefix11900 :
    (∀ m, 2 ≤ m → m < 11901 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (11718439882574,1425) = ledger 11900 := by
  exact extend (n := 11801) (len := 100) (st := (11605888548834,1413)) (out := (11718439882574,1425)) (by decide) prefix11800.1 prefix11800.2 b11801

theorem run11900 : chunk 11899 12994 2 (0,0) = some (11718439882574,1425) := by
  exact chunk_append (a := 11799) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (11605888548834,1413)) (output := (11718439882574,1425)) run11800 b11801

theorem prefix12000 :
    (∀ m, 2 ≤ m → m < 12001 → passes m (ledger (m-1)) (ledger m) = true) ∧
      (11840485572386,1438) = ledger 12000 := by
  exact extend (n := 11901) (len := 100) (st := (11718439882574,1425)) (out := (11840485572386,1438)) (by decide) prefix11900.1 prefix11900.2 b11901

theorem run12000 : chunk 11999 12994 2 (0,0) = some (11840485572386,1438) := by
  exact chunk_append (a := 11899) (b := 100) (f := 12994) (n := 2) (input := (0,0)) (middle := (11718439882574,1425)) (output := (11840485572386,1438)) run11900 b11901

theorem all_cells (n : Nat) (lo : 2 ≤ n) (hi : n ≤ 12000) :
    passes n (ledger (n-1)) (ledger n) = true :=
  prefix12000.1 n lo (by omega)

def SourcePrefixState (n : Nat) (st : Nat × Nat) : Prop :=
  Correspondence.SourceSyntaxCorresponds source program ∧
    chunk (n-1) 12994 2 (0,0) = some st ∧ ledger n = st

theorem source_state1000 : SourcePrefixState 1000 (956245250468,168) :=
  ⟨actual_source_syntax, run1000, prefix1000.2.symm⟩

theorem source_state1008 : SourcePrefixState 1008 (956245250468,168) :=
  ⟨actual_source_syntax, run1008, prefix1008.2.symm⟩

theorem source_state1009 : SourcePrefixState 1009 (963161965386,169) :=
  ⟨actual_source_syntax, run1009, prefix1009.2.symm⟩

theorem source_state1422 : SourcePrefixState 1422 (1345562206256,223) :=
  ⟨actual_source_syntax, run1422, prefix1422.2.symm⟩

theorem source_state1423 : SourcePrefixState 1423 (1352822728744,224) :=
  ⟨actual_source_syntax, run1423, prefix1423.2.symm⟩

theorem source_state1426 : SourcePrefixState 1426 (1352822728744,224) :=
  ⟨actual_source_syntax, run1426, prefix1426.2.symm⟩

theorem source_state1427 : SourcePrefixState 1427 (1360086058250,225) :=
  ⟨actual_source_syntax, run1427, prefix1427.2.symm⟩

theorem source_state2000 : SourcePrefixState 2000 (1939839170578,303) :=
  ⟨actual_source_syntax, run2000, prefix2000.2.symm⟩

theorem source_state2100 : SourcePrefixState 2100 (2046620252322,317) :=
  ⟨actual_source_syntax, run2100, prefix2100.2.symm⟩

theorem source_state12000 : SourcePrefixState 12000 (11840485572386,1438) :=
  ⟨actual_source_syntax, run12000, prefix12000.2.symm⟩

theorem loop_result : stmt 12994 (cellEnv 2 (0,0)) cellStep =
    some (.continuing (cellEnv 12001 (11840485572386,1438))) := by
  exact (chunk_spec run12000).2.trans (stop (11840485572386,1438))

theorem actual_program_result : call 13000 "theta_check_endpoint_cells" [] = some 0 :=
  call_from_loop 12986 (11840485572386,1438) loop_result

theorem actual_main_shape (run : String → Option Nat) :
    mainOutput program run = callSequence run ["theta_check_endpoint_cells"] := rfl

theorem actual_main_output :
    mainOutput program (fun f => call 13000 f []) = some [0] := by
  rw [actual_main_shape]
  simp only [callSequence, actual_program_result, Option.bind_some]
  rfl

theorem source_main : Correspondence.SourceSyntaxCorresponds source program ∧
    mainOutput program (fun f => call 13000 f []) = some [0] :=
  ⟨actual_source_syntax, actual_main_output⟩

#print axioms all_cells
#print axioms source_state2000
#print axioms source_state2100
#print axioms actual_program_result
#print axioms source_main
end ButheRepair.ThetaPV.Verified
