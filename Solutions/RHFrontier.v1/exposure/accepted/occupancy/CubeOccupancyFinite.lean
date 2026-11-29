/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import CubeOccupancyBase
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
noncomputable section
namespace CubeOccupancy

theorem finite_9 : Threshold 9 := cert_cube [
  751, 757, 761, 769, 773, 787, 797, 809, 811, 827, 829, 839, 853, 859, 863, 877,
  881, 883, 887, 907, 911, 919, 929, 941, 947, 953, 971, 977, 983, 991] (by decide +kernel)

theorem finite_10 : Threshold 10 := cert_cube [
  1033, 1039, 1049, 1051, 1069, 1087, 1093, 1097, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171,
  1193, 1201, 1213, 1217, 1231, 1237, 1249, 1259, 1279, 1283, 1297, 1307, 1327] (by decide +kernel)

theorem finite_11 : Threshold 11 := cert_cube [
  1361, 1367, 1373, 1381, 1409, 1427, 1433, 1439, 1459, 1487, 1493, 1499, 1511, 1543, 1553, 1559,
  1571, 1601, 1613, 1619, 1627, 1657, 1663, 1667, 1669, 1709, 1723] (by decide +kernel)

theorem finite_12 : Threshold 12 := cert_cube [
  1777, 1783, 1787, 1789, 1823, 1831, 1847, 1861, 1889, 1901, 1913, 1933, 1951, 1973, 1979, 2003,
  2017, 2029, 2039, 2069, 2089, 2099, 2111, 2141, 2153, 2161, 2179] (by decide +kernel)

theorem finite_13 : Threshold 13 := cert_cube [
  2267, 2269, 2273, 2281, 2341, 2347, 2351, 2357, 2411, 2417, 2423, 2441, 2473, 2477, 2503, 2521,
  2551, 2557, 2579, 2593, 2621, 2633, 2663, 2677, 2699, 2713] (by decide +kernel)

theorem finite_14 : Threshold 14 := cert_cube [
  2803, 2819, 2833, 2837, 2897, 2909, 2917, 2927, 2971, 3001, 3011, 3023, 3067, 3083, 3089, 3119,
  3163, 3169, 3181, 3209, 3257, 3259, 3271, 3301, 3343, 3347, 3361] (by decide +kernel)

theorem finite_15 : Threshold 15 := cert_cube [
  3461, 3463, 3467, 3469, 3547, 3557, 3559, 3571, 3637, 3643, 3659, 3677, 3733, 3739, 3769, 3779,
  3833, 3847, 3877, 3889, 3943, 3947, 3967, 3989, 4051, 4057, 4073] (by decide +kernel)

theorem finite_16 : Threshold 16 := cert_cube [
  4201, 4211, 4217, 4219, 4297, 4327, 4337, 4339, 4423, 4451, 4457, 4463, 4549, 4561, 4567, 4583,
  4673, 4679, 4691, 4703, 4799, 4801, 4813, 4817] (by decide +kernel)

theorem finite_17 : Threshold 17 := cert_cube [
  5021, 5023, 5039, 5051, 5147, 5153, 5179, 5189, 5279, 5281, 5309, 5323, 5417, 5419, 5443, 5449,
  5531, 5557, 5581, 5591, 5669, 5693, 5711, 5717, 5807] (by decide +kernel)

theorem finite_18 : Threshold 18 := cert_cube [
  5939, 5953, 5981, 5987, 6091, 6101, 6133, 6143, 6247, 6257, 6287, 6301, 6389, 6397, 6427, 6451,
  6547, 6553, 6581, 6607, 6703, 6709, 6737, 6763] (by decide +kernel)

theorem finite_19 : Threshold 19 := cert_cube [
  7001, 7013, 7019, 7027, 7159, 7177, 7187, 7193, 7333, 7349, 7351, 7369, 7507, 7517, 7523, 7541,
  7681, 7691, 7699, 7717, 7853, 7867, 7873, 7883] (by decide +kernel)

theorem finite_20 : Threshold 20 := cert_cube [
  8167, 8171, 8179, 8191, 8353, 8363, 8369, 8377, 8537, 8539, 8543, 8563, 8719, 8731, 8737, 8753,
  8893, 8923, 8929, 8941, 9067, 9103, 9109, 9133] (by decide +kernel)

theorem finite_21 : Threshold 21 := cert_cube [
  9461, 9463, 9467, 9473, 9649, 9661, 9677, 9679, 9859, 9871, 9883, 9887, 10069, 10079, 10093, 10099,
  10273, 10289, 10303, 10313, 10487, 10499, 10501, 10513] (by decide +kernel)

theorem finite_22 : Threshold 22 := cert_cube [
  10859, 10861, 10867, 10883, 11083, 11087, 11093, 11117, 11311, 11317, 11321, 11351, 11527, 11549, 11551, 11579,
  11743, 11779, 11783, 11813, 11971, 12007, 12011, 12043] (by decide +kernel)

theorem finite_23 : Threshold 23 := cert_cube [
  12401, 12409, 12413, 12421, 12647, 12653, 12659, 12671, 12899, 12907, 12911, 12923, 13151, 13159, 13163, 13177,
  13399, 13411, 13417, 13421, 13627, 13633, 13649, 13669] (by decide +kernel)

theorem finite_24 : Threshold 24 := cert_cube [
  14071, 14081, 14083, 14087, 14323, 14327, 14341, 14347, 14563, 14591, 14593, 14621, 14831, 14867, 14869, 14897,
  15107, 15137, 15139, 15173, 15383, 15401, 15413, 15451] (by decide +kernel)

theorem finite_25 : Threshold 25 := cert_cube [
  15907, 15913, 15919, 15923, 16189, 16193, 16217, 16223, 16481, 16487, 16493, 16519, 16759, 16763, 16787, 16811,
  17047, 17053, 17077, 17107, 17341, 17351, 17377, 17401] (by decide +kernel)

theorem finite_26 : Threshold 26 := cert_cube [
  17851, 17863, 17881, 17891, 18169, 18181, 18199, 18217, 18493, 18503, 18523, 18541, 18797, 18803, 18839, 18859,
  19087, 19121, 19163, 19183, 19403, 19447, 19489, 19507] (by decide +kernel)

theorem finite_27 : Threshold 27 := cert_cube [
  20011, 20021, 20023, 20029, 20353, 20357, 20359, 20369, 20681, 20693, 20707, 20719, 21019, 21023, 21031, 21067,
  21341, 21347, 21379, 21407, 21673, 21683, 21727, 21757] (by decide +kernel)

theorem finite_28 : Threshold 28 := cert_cube [
  22283, 22291, 22303, 22307, 22643, 22651, 22669, 22679, 23017, 23027, 23041, 23053, 23369, 23371, 23399, 23417,
  23743, 23747, 23773, 23789, 24113, 24121, 24137, 24151] (by decide +kernel)

theorem finite_29 : Threshold 29 := cert_cube [
  24763, 24767, 24781, 24793, 25163, 25171, 25183, 25189, 25541, 25561, 25583, 25589, 25943, 25951, 25969, 25981,
  26339, 26347, 26357, 26371, 26729, 26731, 26737, 26759] (by decide +kernel)

theorem finite_30 : Threshold 30 := cert_cube [
  27407, 27409, 27427, 27431, 27823, 27827, 27847, 27851, 28219, 28229, 28279, 28283, 28649, 28661, 28703, 28711,
  29063, 29077, 29131, 29137, 29483, 29501, 29537, 29569] (by decide +kernel)

theorem finite_31 : Threshold 31 := cert_cube [
  30203, 30211, 30223, 30241, 30661, 30671, 30677, 30697, 31091, 31121, 31123, 31153, 31547, 31573, 31583, 31607,
  32003, 32027, 32029, 32063, 32443, 32467, 32479, 32507] (by decide +kernel)

theorem finite_bridge {n : ℕ} (h0 : 9 ≤ n) (h1 : n < 32) : Threshold n := by
  interval_cases n <;> first
  | exact finite_9
  | exact finite_10
  | exact finite_11
  | exact finite_12
  | exact finite_13
  | exact finite_14
  | exact finite_15
  | exact finite_16
  | exact finite_17
  | exact finite_18
  | exact finite_19
  | exact finite_20
  | exact finite_21
  | exact finite_22
  | exact finite_23
  | exact finite_24
  | exact finite_25
  | exact finite_26
  | exact finite_27
  | exact finite_28
  | exact finite_29
  | exact finite_30
  | exact finite_31
#print axioms finite_bridge
end CubeOccupancy
