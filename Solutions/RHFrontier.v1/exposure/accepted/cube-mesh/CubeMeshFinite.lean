/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import CubeMeshData0
import CubeMeshData1
import CubeMeshData2
import CubeMeshData3
namespace CubeWindow.Cert
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem finite_four (z : ℝ) (hl : 1 ≤ z) (hr : z ≤ 2981) : Four z := by
  rcases le_or_gt z ((10144 : ℝ)/8) with hh40 | hh40
  · rcases le_or_gt z ((3424 : ℝ)/8) with hh20 | hh20
    · rcases le_or_gt z ((64 : ℝ)/8) with hh10 | hh10
      · rcases le_or_gt z ((304 : ℝ)/64) with hh5 | hh5
        · rcases le_or_gt z ((160 : ℝ)/64) with hh2 | hh2
          · rcases le_or_gt z ((112 : ℝ)/64) with hh1 | hh1
            · exact C0_0 z (by linarith only [hl]) (by linarith only [hh1])
            · exact C1_0 z (by linarith only [hh1]) (by linarith only [hh2])
          · rcases le_or_gt z ((208 : ℝ)/64) with hh3 | hh3
            · exact C2_0 z (by linarith only [hh2]) (by linarith only [hh3])
            · rcases le_or_gt z ((256 : ℝ)/64) with hh4 | hh4
              · exact C3_0 z (by linarith only [hh3]) (by linarith only [hh4])
              · exact C0_1 z (by linarith only [hh4]) (by linarith only [hh5])
        · rcases le_or_gt z ((400 : ℝ)/64) with hh7 | hh7
          · rcases le_or_gt z ((352 : ℝ)/64) with hh6 | hh6
            · exact C1_1 z (by linarith only [hh5]) (by linarith only [hh6])
            · exact C2_1 z (by linarith only [hh6]) (by linarith only [hh7])
          · rcases le_or_gt z ((448 : ℝ)/64) with hh8 | hh8
            · exact C3_1 z (by linarith only [hh7]) (by linarith only [hh8])
            · rcases le_or_gt z ((496 : ℝ)/64) with hh9 | hh9
              · exact C0_2 z (by linarith only [hh8]) (by linarith only [hh9])
              · exact C1_2 z (by linarith only [hh9]) (by linarith only [hh10])
      · rcases le_or_gt z ((1744 : ℝ)/8) with hh15 | hh15
        · rcases le_or_gt z ((736 : ℝ)/8) with hh12 | hh12
          · rcases le_or_gt z ((400 : ℝ)/8) with hh11 | hh11
            · exact C2_2 z (by linarith only [hh10]) (by linarith only [hh11])
            · exact C3_2 z (by linarith only [hh11]) (by linarith only [hh12])
          · rcases le_or_gt z ((1072 : ℝ)/8) with hh13 | hh13
            · exact C0_3 z (by linarith only [hh12]) (by linarith only [hh13])
            · rcases le_or_gt z ((1408 : ℝ)/8) with hh14 | hh14
              · exact C1_3 z (by linarith only [hh13]) (by linarith only [hh14])
              · exact C2_3 z (by linarith only [hh14]) (by linarith only [hh15])
        · rcases le_or_gt z ((2416 : ℝ)/8) with hh17 | hh17
          · rcases le_or_gt z ((2080 : ℝ)/8) with hh16 | hh16
            · exact C3_3 z (by linarith only [hh15]) (by linarith only [hh16])
            · exact C0_4 z (by linarith only [hh16]) (by linarith only [hh17])
          · rcases le_or_gt z ((2752 : ℝ)/8) with hh18 | hh18
            · exact C1_4 z (by linarith only [hh17]) (by linarith only [hh18])
            · rcases le_or_gt z ((3088 : ℝ)/8) with hh19 | hh19
              · exact C2_4 z (by linarith only [hh18]) (by linarith only [hh19])
              · exact C3_4 z (by linarith only [hh19]) (by linarith only [hh20])
    · rcases le_or_gt z ((6784 : ℝ)/8) with hh30 | hh30
      · rcases le_or_gt z ((5104 : ℝ)/8) with hh25 | hh25
        · rcases le_or_gt z ((4096 : ℝ)/8) with hh22 | hh22
          · rcases le_or_gt z ((3760 : ℝ)/8) with hh21 | hh21
            · exact C0_5 z (by linarith only [hh20]) (by linarith only [hh21])
            · exact C1_5 z (by linarith only [hh21]) (by linarith only [hh22])
          · rcases le_or_gt z ((4432 : ℝ)/8) with hh23 | hh23
            · exact C2_5 z (by linarith only [hh22]) (by linarith only [hh23])
            · rcases le_or_gt z ((4768 : ℝ)/8) with hh24 | hh24
              · exact C3_5 z (by linarith only [hh23]) (by linarith only [hh24])
              · exact C0_6 z (by linarith only [hh24]) (by linarith only [hh25])
        · rcases le_or_gt z ((5776 : ℝ)/8) with hh27 | hh27
          · rcases le_or_gt z ((5440 : ℝ)/8) with hh26 | hh26
            · exact C1_6 z (by linarith only [hh25]) (by linarith only [hh26])
            · exact C2_6 z (by linarith only [hh26]) (by linarith only [hh27])
          · rcases le_or_gt z ((6112 : ℝ)/8) with hh28 | hh28
            · exact C3_6 z (by linarith only [hh27]) (by linarith only [hh28])
            · rcases le_or_gt z ((6448 : ℝ)/8) with hh29 | hh29
              · exact C0_7 z (by linarith only [hh28]) (by linarith only [hh29])
              · exact C1_7 z (by linarith only [hh29]) (by linarith only [hh30])
      · rcases le_or_gt z ((8464 : ℝ)/8) with hh35 | hh35
        · rcases le_or_gt z ((7456 : ℝ)/8) with hh32 | hh32
          · rcases le_or_gt z ((7120 : ℝ)/8) with hh31 | hh31
            · exact C2_7 z (by linarith only [hh30]) (by linarith only [hh31])
            · exact C3_7 z (by linarith only [hh31]) (by linarith only [hh32])
          · rcases le_or_gt z ((7792 : ℝ)/8) with hh33 | hh33
            · exact C0_8 z (by linarith only [hh32]) (by linarith only [hh33])
            · rcases le_or_gt z ((8128 : ℝ)/8) with hh34 | hh34
              · exact C1_8 z (by linarith only [hh33]) (by linarith only [hh34])
              · exact C2_8 z (by linarith only [hh34]) (by linarith only [hh35])
        · rcases le_or_gt z ((9136 : ℝ)/8) with hh37 | hh37
          · rcases le_or_gt z ((8800 : ℝ)/8) with hh36 | hh36
            · exact C3_8 z (by linarith only [hh35]) (by linarith only [hh36])
            · exact C0_9 z (by linarith only [hh36]) (by linarith only [hh37])
          · rcases le_or_gt z ((9472 : ℝ)/8) with hh38 | hh38
            · exact C1_9 z (by linarith only [hh37]) (by linarith only [hh38])
            · rcases le_or_gt z ((9808 : ℝ)/8) with hh39 | hh39
              · exact C2_9 z (by linarith only [hh38]) (by linarith only [hh39])
              · exact C3_9 z (by linarith only [hh39]) (by linarith only [hh40])
  · rcases le_or_gt z ((16864 : ℝ)/8) with hh60 | hh60
    · rcases le_or_gt z ((13504 : ℝ)/8) with hh50 | hh50
      · rcases le_or_gt z ((11824 : ℝ)/8) with hh45 | hh45
        · rcases le_or_gt z ((10816 : ℝ)/8) with hh42 | hh42
          · rcases le_or_gt z ((10480 : ℝ)/8) with hh41 | hh41
            · exact C0_10 z (by linarith only [hh40]) (by linarith only [hh41])
            · exact C1_10 z (by linarith only [hh41]) (by linarith only [hh42])
          · rcases le_or_gt z ((11152 : ℝ)/8) with hh43 | hh43
            · exact C2_10 z (by linarith only [hh42]) (by linarith only [hh43])
            · rcases le_or_gt z ((11488 : ℝ)/8) with hh44 | hh44
              · exact C3_10 z (by linarith only [hh43]) (by linarith only [hh44])
              · exact C0_11 z (by linarith only [hh44]) (by linarith only [hh45])
        · rcases le_or_gt z ((12496 : ℝ)/8) with hh47 | hh47
          · rcases le_or_gt z ((12160 : ℝ)/8) with hh46 | hh46
            · exact C1_11 z (by linarith only [hh45]) (by linarith only [hh46])
            · exact C2_11 z (by linarith only [hh46]) (by linarith only [hh47])
          · rcases le_or_gt z ((12832 : ℝ)/8) with hh48 | hh48
            · exact C3_11 z (by linarith only [hh47]) (by linarith only [hh48])
            · rcases le_or_gt z ((13168 : ℝ)/8) with hh49 | hh49
              · exact C0_12 z (by linarith only [hh48]) (by linarith only [hh49])
              · exact C1_12 z (by linarith only [hh49]) (by linarith only [hh50])
      · rcases le_or_gt z ((15184 : ℝ)/8) with hh55 | hh55
        · rcases le_or_gt z ((14176 : ℝ)/8) with hh52 | hh52
          · rcases le_or_gt z ((13840 : ℝ)/8) with hh51 | hh51
            · exact C2_12 z (by linarith only [hh50]) (by linarith only [hh51])
            · exact C3_12 z (by linarith only [hh51]) (by linarith only [hh52])
          · rcases le_or_gt z ((14512 : ℝ)/8) with hh53 | hh53
            · exact C0_13 z (by linarith only [hh52]) (by linarith only [hh53])
            · rcases le_or_gt z ((14848 : ℝ)/8) with hh54 | hh54
              · exact C1_13 z (by linarith only [hh53]) (by linarith only [hh54])
              · exact C2_13 z (by linarith only [hh54]) (by linarith only [hh55])
        · rcases le_or_gt z ((15856 : ℝ)/8) with hh57 | hh57
          · rcases le_or_gt z ((15520 : ℝ)/8) with hh56 | hh56
            · exact C3_13 z (by linarith only [hh55]) (by linarith only [hh56])
            · exact C0_14 z (by linarith only [hh56]) (by linarith only [hh57])
          · rcases le_or_gt z ((16192 : ℝ)/8) with hh58 | hh58
            · exact C1_14 z (by linarith only [hh57]) (by linarith only [hh58])
            · rcases le_or_gt z ((16528 : ℝ)/8) with hh59 | hh59
              · exact C2_14 z (by linarith only [hh58]) (by linarith only [hh59])
              · exact C3_14 z (by linarith only [hh59]) (by linarith only [hh60])
    · rcases le_or_gt z ((20224 : ℝ)/8) with hh70 | hh70
      · rcases le_or_gt z ((18544 : ℝ)/8) with hh65 | hh65
        · rcases le_or_gt z ((17536 : ℝ)/8) with hh62 | hh62
          · rcases le_or_gt z ((17200 : ℝ)/8) with hh61 | hh61
            · exact C0_15 z (by linarith only [hh60]) (by linarith only [hh61])
            · exact C1_15 z (by linarith only [hh61]) (by linarith only [hh62])
          · rcases le_or_gt z ((17872 : ℝ)/8) with hh63 | hh63
            · exact C2_15 z (by linarith only [hh62]) (by linarith only [hh63])
            · rcases le_or_gt z ((18208 : ℝ)/8) with hh64 | hh64
              · exact C3_15 z (by linarith only [hh63]) (by linarith only [hh64])
              · exact C0_16 z (by linarith only [hh64]) (by linarith only [hh65])
        · rcases le_or_gt z ((19216 : ℝ)/8) with hh67 | hh67
          · rcases le_or_gt z ((18880 : ℝ)/8) with hh66 | hh66
            · exact C1_16 z (by linarith only [hh65]) (by linarith only [hh66])
            · exact C2_16 z (by linarith only [hh66]) (by linarith only [hh67])
          · rcases le_or_gt z ((19552 : ℝ)/8) with hh68 | hh68
            · exact C3_16 z (by linarith only [hh67]) (by linarith only [hh68])
            · rcases le_or_gt z ((19888 : ℝ)/8) with hh69 | hh69
              · exact C0_17 z (by linarith only [hh68]) (by linarith only [hh69])
              · exact C1_17 z (by linarith only [hh69]) (by linarith only [hh70])
      · rcases le_or_gt z ((21904 : ℝ)/8) with hh75 | hh75
        · rcases le_or_gt z ((20896 : ℝ)/8) with hh72 | hh72
          · rcases le_or_gt z ((20560 : ℝ)/8) with hh71 | hh71
            · exact C2_17 z (by linarith only [hh70]) (by linarith only [hh71])
            · exact C3_17 z (by linarith only [hh71]) (by linarith only [hh72])
          · rcases le_or_gt z ((21232 : ℝ)/8) with hh73 | hh73
            · exact C0_18 z (by linarith only [hh72]) (by linarith only [hh73])
            · rcases le_or_gt z ((21568 : ℝ)/8) with hh74 | hh74
              · exact C1_18 z (by linarith only [hh73]) (by linarith only [hh74])
              · exact C2_18 z (by linarith only [hh74]) (by linarith only [hh75])
        · rcases le_or_gt z ((22912 : ℝ)/8) with hh78 | hh78
          · rcases le_or_gt z ((22240 : ℝ)/8) with hh76 | hh76
            · exact C3_18 z (by linarith only [hh75]) (by linarith only [hh76])
            · rcases le_or_gt z ((22576 : ℝ)/8) with hh77 | hh77
              · exact C0_19 z (by linarith only [hh76]) (by linarith only [hh77])
              · exact C1_19 z (by linarith only [hh77]) (by linarith only [hh78])
          · rcases le_or_gt z ((23248 : ℝ)/8) with hh79 | hh79
            · exact C2_19 z (by linarith only [hh78]) (by linarith only [hh79])
            · rcases le_or_gt z ((23584 : ℝ)/8) with hh80 | hh80
              · exact C3_19 z (by linarith only [hh79]) (by linarith only [hh80])
              · exact C0_20 z (by linarith only [hh80]) (by linarith only [hr])
end CubeWindow.Cert
#print axioms CubeWindow.Cert.finite_four
