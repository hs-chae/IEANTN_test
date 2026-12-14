import OriginalClosure.VectorFirst

namespace OriginalClosure.VectorFirst
open FreshFP SemanticFP FFTCore

set_option maxRecDepth 131072
set_option maxHeartbeats 0

/-- Each kernel reduction checks the program counter before every source step in the original block. -/
private theorem block0 : Segment 288 c0_0 c0_12 := by
  refine join (n:=24) (m:=264) (segment h0_0 (by rfl)) ?_
  refine join (n:=24) (m:=240) (segment h0_1 (by rfl)) ?_
  refine join (n:=24) (m:=216) (segment h0_2 (by rfl)) ?_
  refine join (n:=24) (m:=192) (segment h0_3 (by rfl)) ?_
  refine join (n:=24) (m:=168) (segment h0_4 (by rfl)) ?_
  refine join (n:=24) (m:=144) (segment h0_5 (by rfl)) ?_
  refine join (n:=24) (m:=120) (segment h0_6 (by rfl)) ?_
  refine join (n:=24) (m:=96) (segment h0_7 (by rfl)) ?_
  refine join (n:=24) (m:=72) (segment h0_8 (by rfl)) ?_
  refine join (n:=24) (m:=48) (segment h0_9 (by rfl)) ?_
  refine join (n:=24) (m:=24) (segment h0_10 (by rfl)) ?_
  exact segment h0_11 (by rfl)

private theorem block1 : Segment 288 c1_12 c1_24 := by
  refine join (n:=24) (m:=264) (segment h1_12 (by rfl)) ?_
  refine join (n:=24) (m:=240) (segment h1_13 (by rfl)) ?_
  refine join (n:=24) (m:=216) (segment h1_14 (by rfl)) ?_
  refine join (n:=24) (m:=192) (segment h1_15 (by rfl)) ?_
  refine join (n:=24) (m:=168) (segment h1_16 (by rfl)) ?_
  refine join (n:=24) (m:=144) (segment h1_17 (by rfl)) ?_
  refine join (n:=24) (m:=120) (segment h1_18 (by rfl)) ?_
  refine join (n:=24) (m:=96) (segment h1_19 (by rfl)) ?_
  refine join (n:=24) (m:=72) (segment h1_20 (by rfl)) ?_
  refine join (n:=24) (m:=48) (segment h1_21 (by rfl)) ?_
  refine join (n:=24) (m:=24) (segment h1_22 (by rfl)) ?_
  exact segment h1_23 (by rfl)

private theorem block2 : Segment 288 c2_24 c2_36 := by
  refine join (n:=24) (m:=264) (segment h2_24 (by rfl)) ?_
  refine join (n:=24) (m:=240) (segment h2_25 (by rfl)) ?_
  refine join (n:=24) (m:=216) (segment h2_26 (by rfl)) ?_
  refine join (n:=24) (m:=192) (segment h2_27 (by rfl)) ?_
  refine join (n:=24) (m:=168) (segment h2_28 (by rfl)) ?_
  refine join (n:=24) (m:=144) (segment h2_29 (by rfl)) ?_
  refine join (n:=24) (m:=120) (segment h2_30 (by rfl)) ?_
  refine join (n:=24) (m:=96) (segment h2_31 (by rfl)) ?_
  refine join (n:=24) (m:=72) (segment h2_32 (by rfl)) ?_
  refine join (n:=24) (m:=48) (segment h2_33 (by rfl)) ?_
  refine join (n:=24) (m:=24) (segment h2_34 (by rfl)) ?_
  exact segment h2_35 (by rfl)

private theorem block3 : Segment 288 c3_36 c3_48 := by
  refine join (n:=24) (m:=264) (segment h3_36 (by rfl)) ?_
  refine join (n:=24) (m:=240) (segment h3_37 (by rfl)) ?_
  refine join (n:=24) (m:=216) (segment h3_38 (by rfl)) ?_
  refine join (n:=24) (m:=192) (segment h3_39 (by rfl)) ?_
  refine join (n:=24) (m:=168) (segment h3_40 (by rfl)) ?_
  refine join (n:=24) (m:=144) (segment h3_41 (by rfl)) ?_
  refine join (n:=24) (m:=120) (segment h3_42 (by rfl)) ?_
  refine join (n:=24) (m:=96) (segment h3_43 (by rfl)) ?_
  refine join (n:=24) (m:=72) (segment h3_44 (by rfl)) ?_
  refine join (n:=24) (m:=48) (segment h3_45 (by rfl)) ?_
  refine join (n:=24) (m:=24) (segment h3_46 (by rfl)) ?_
  exact segment h3_47 (by rfl)

private theorem block4 : Segment 288 c4_48 c4_60 := by
  refine join (n:=24) (m:=264) (segment h4_48 (by rfl)) ?_
  refine join (n:=24) (m:=240) (segment h4_49 (by rfl)) ?_
  refine join (n:=24) (m:=216) (segment h4_50 (by rfl)) ?_
  refine join (n:=24) (m:=192) (segment h4_51 (by rfl)) ?_
  refine join (n:=24) (m:=168) (segment h4_52 (by rfl)) ?_
  refine join (n:=24) (m:=144) (segment h4_53 (by rfl)) ?_
  refine join (n:=24) (m:=120) (segment h4_54 (by rfl)) ?_
  refine join (n:=24) (m:=96) (segment h4_55 (by rfl)) ?_
  refine join (n:=24) (m:=72) (segment h4_56 (by rfl)) ?_
  refine join (n:=24) (m:=48) (segment h4_57 (by rfl)) ?_
  refine join (n:=24) (m:=24) (segment h4_58 (by rfl)) ?_
  exact segment h4_59 (by rfl)

private theorem block5 : Segment 288 c5_60 c5_72 := by
  refine join (n:=24) (m:=264) (segment h5_60 (by rfl)) ?_
  refine join (n:=24) (m:=240) (segment h5_61 (by rfl)) ?_
  refine join (n:=24) (m:=216) (segment h5_62 (by rfl)) ?_
  refine join (n:=24) (m:=192) (segment h5_63 (by rfl)) ?_
  refine join (n:=24) (m:=168) (segment h5_64 (by rfl)) ?_
  refine join (n:=24) (m:=144) (segment h5_65 (by rfl)) ?_
  refine join (n:=24) (m:=120) (segment h5_66 (by rfl)) ?_
  refine join (n:=24) (m:=96) (segment h5_67 (by rfl)) ?_
  refine join (n:=24) (m:=72) (segment h5_68 (by rfl)) ?_
  refine join (n:=24) (m:=48) (segment h5_69 (by rfl)) ?_
  refine join (n:=24) (m:=24) (segment h5_70 (by rfl)) ?_
  exact segment h5_71 (by rfl)

private theorem block6 : Segment 288 c6_72 c6_84 := by
  refine join (n:=24) (m:=264) (segment h6_72 (by rfl)) ?_
  refine join (n:=24) (m:=240) (segment h6_73 (by rfl)) ?_
  refine join (n:=24) (m:=216) (segment h6_74 (by rfl)) ?_
  refine join (n:=24) (m:=192) (segment h6_75 (by rfl)) ?_
  refine join (n:=24) (m:=168) (segment h6_76 (by rfl)) ?_
  refine join (n:=24) (m:=144) (segment h6_77 (by rfl)) ?_
  refine join (n:=24) (m:=120) (segment h6_78 (by rfl)) ?_
  refine join (n:=24) (m:=96) (segment h6_79 (by rfl)) ?_
  refine join (n:=24) (m:=72) (segment h6_80 (by rfl)) ?_
  refine join (n:=24) (m:=48) (segment h6_81 (by rfl)) ?_
  refine join (n:=24) (m:=24) (segment h6_82 (by rfl)) ?_
  exact segment h6_83 (by rfl)

private theorem block7 : Segment 288 c7_84 c7_96 := by
  refine join (n:=24) (m:=264) (segment h7_84 (by rfl)) ?_
  refine join (n:=24) (m:=240) (segment h7_85 (by rfl)) ?_
  refine join (n:=24) (m:=216) (segment h7_86 (by rfl)) ?_
  refine join (n:=24) (m:=192) (segment h7_87 (by rfl)) ?_
  refine join (n:=24) (m:=168) (segment h7_88 (by rfl)) ?_
  refine join (n:=24) (m:=144) (segment h7_89 (by rfl)) ?_
  refine join (n:=24) (m:=120) (segment h7_90 (by rfl)) ?_
  refine join (n:=24) (m:=96) (segment h7_91 (by rfl)) ?_
  refine join (n:=24) (m:=72) (segment h7_92 (by rfl)) ?_
  refine join (n:=24) (m:=48) (segment h7_93 (by rfl)) ?_
  refine join (n:=24) (m:=24) (segment h7_94 (by rfl)) ?_
  exact segment h7_95 (by rfl)

private theorem block8 : Segment 288 c8_96 c8_108 := by
  refine join (n:=24) (m:=264) (segment h8_96 (by rfl)) ?_
  refine join (n:=24) (m:=240) (segment h8_97 (by rfl)) ?_
  refine join (n:=24) (m:=216) (segment h8_98 (by rfl)) ?_
  refine join (n:=24) (m:=192) (segment h8_99 (by rfl)) ?_
  refine join (n:=24) (m:=168) (segment h8_100 (by rfl)) ?_
  refine join (n:=24) (m:=144) (segment h8_101 (by rfl)) ?_
  refine join (n:=24) (m:=120) (segment h8_102 (by rfl)) ?_
  refine join (n:=24) (m:=96) (segment h8_103 (by rfl)) ?_
  refine join (n:=24) (m:=72) (segment h8_104 (by rfl)) ?_
  refine join (n:=24) (m:=48) (segment h8_105 (by rfl)) ?_
  refine join (n:=24) (m:=24) (segment h8_106 (by rfl)) ?_
  exact segment h8_107 (by rfl)

private theorem block9 : Segment 288 c9_108 c9_120 := by
  refine join (n:=24) (m:=264) (segment h9_108 (by rfl)) ?_
  refine join (n:=24) (m:=240) (segment h9_109 (by rfl)) ?_
  refine join (n:=24) (m:=216) (segment h9_110 (by rfl)) ?_
  refine join (n:=24) (m:=192) (segment h9_111 (by rfl)) ?_
  refine join (n:=24) (m:=168) (segment h9_112 (by rfl)) ?_
  refine join (n:=24) (m:=144) (segment h9_113 (by rfl)) ?_
  refine join (n:=24) (m:=120) (segment h9_114 (by rfl)) ?_
  refine join (n:=24) (m:=96) (segment h9_115 (by rfl)) ?_
  refine join (n:=24) (m:=72) (segment h9_116 (by rfl)) ?_
  refine join (n:=24) (m:=48) (segment h9_117 (by rfl)) ?_
  refine join (n:=24) (m:=24) (segment h9_118 (by rfl)) ?_
  exact segment h9_119 (by rfl)

private theorem block10 : Segment 288 c10_120 c10_132 := by
  refine join (n:=24) (m:=264) (segment h10_120 (by rfl)) ?_
  refine join (n:=24) (m:=240) (segment h10_121 (by rfl)) ?_
  refine join (n:=24) (m:=216) (segment h10_122 (by rfl)) ?_
  refine join (n:=24) (m:=192) (segment h10_123 (by rfl)) ?_
  refine join (n:=24) (m:=168) (segment h10_124 (by rfl)) ?_
  refine join (n:=24) (m:=144) (segment h10_125 (by rfl)) ?_
  refine join (n:=24) (m:=120) (segment h10_126 (by rfl)) ?_
  refine join (n:=24) (m:=96) (segment h10_127 (by rfl)) ?_
  refine join (n:=24) (m:=72) (segment h10_128 (by rfl)) ?_
  refine join (n:=24) (m:=48) (segment h10_129 (by rfl)) ?_
  refine join (n:=24) (m:=24) (segment h10_130 (by rfl)) ?_
  exact segment h10_131 (by rfl)

private theorem block11 : Segment 288 c11_132 c11_144 := by
  refine join (n:=24) (m:=264) (segment h11_132 (by rfl)) ?_
  refine join (n:=24) (m:=240) (segment h11_133 (by rfl)) ?_
  refine join (n:=24) (m:=216) (segment h11_134 (by rfl)) ?_
  refine join (n:=24) (m:=192) (segment h11_135 (by rfl)) ?_
  refine join (n:=24) (m:=168) (segment h11_136 (by rfl)) ?_
  refine join (n:=24) (m:=144) (segment h11_137 (by rfl)) ?_
  refine join (n:=24) (m:=120) (segment h11_138 (by rfl)) ?_
  refine join (n:=24) (m:=96) (segment h11_139 (by rfl)) ?_
  refine join (n:=24) (m:=72) (segment h11_140 (by rfl)) ?_
  refine join (n:=24) (m:=48) (segment h11_141 (by rfl)) ?_
  refine join (n:=24) (m:=24) (segment h11_142 (by rfl)) ?_
  exact segment h11_143 (by rfl)

private theorem block12 : Segment 288 c12_144 c12_156 := by
  refine join (n:=24) (m:=264) (segment h12_144 (by rfl)) ?_
  refine join (n:=24) (m:=240) (segment h12_145 (by rfl)) ?_
  refine join (n:=24) (m:=216) (segment h12_146 (by rfl)) ?_
  refine join (n:=24) (m:=192) (segment h12_147 (by rfl)) ?_
  refine join (n:=24) (m:=168) (segment h12_148 (by rfl)) ?_
  refine join (n:=24) (m:=144) (segment h12_149 (by rfl)) ?_
  refine join (n:=24) (m:=120) (segment h12_150 (by rfl)) ?_
  refine join (n:=24) (m:=96) (segment h12_151 (by rfl)) ?_
  refine join (n:=24) (m:=72) (segment h12_152 (by rfl)) ?_
  refine join (n:=24) (m:=48) (segment h12_153 (by rfl)) ?_
  refine join (n:=24) (m:=24) (segment h12_154 (by rfl)) ?_
  exact segment h12_155 (by rfl)

private theorem block13 : Segment 288 c13_156 c13_168 := by
  refine join (n:=24) (m:=264) (segment h13_156 (by rfl)) ?_
  refine join (n:=24) (m:=240) (segment h13_157 (by rfl)) ?_
  refine join (n:=24) (m:=216) (segment h13_158 (by rfl)) ?_
  refine join (n:=24) (m:=192) (segment h13_159 (by rfl)) ?_
  refine join (n:=24) (m:=168) (segment h13_160 (by rfl)) ?_
  refine join (n:=24) (m:=144) (segment h13_161 (by rfl)) ?_
  refine join (n:=24) (m:=120) (segment h13_162 (by rfl)) ?_
  refine join (n:=24) (m:=96) (segment h13_163 (by rfl)) ?_
  refine join (n:=24) (m:=72) (segment h13_164 (by rfl)) ?_
  refine join (n:=24) (m:=48) (segment h13_165 (by rfl)) ?_
  refine join (n:=24) (m:=24) (segment h13_166 (by rfl)) ?_
  exact segment h13_167 (by rfl)

private theorem block14 : Segment 288 c14_168 c14_180 := by
  refine join (n:=24) (m:=264) (segment h14_168 (by rfl)) ?_
  refine join (n:=24) (m:=240) (segment h14_169 (by rfl)) ?_
  refine join (n:=24) (m:=216) (segment h14_170 (by rfl)) ?_
  refine join (n:=24) (m:=192) (segment h14_171 (by rfl)) ?_
  refine join (n:=24) (m:=168) (segment h14_172 (by rfl)) ?_
  refine join (n:=24) (m:=144) (segment h14_173 (by rfl)) ?_
  refine join (n:=24) (m:=120) (segment h14_174 (by rfl)) ?_
  refine join (n:=24) (m:=96) (segment h14_175 (by rfl)) ?_
  refine join (n:=24) (m:=72) (segment h14_176 (by rfl)) ?_
  refine join (n:=24) (m:=48) (segment h14_177 (by rfl)) ?_
  refine join (n:=24) (m:=24) (segment h14_178 (by rfl)) ?_
  exact segment h14_179 (by rfl)

private theorem block15 : Segment 288 c15_180 c15_192 := by
  refine join (n:=24) (m:=264) (segment h15_180 (by rfl)) ?_
  refine join (n:=24) (m:=240) (segment h15_181 (by rfl)) ?_
  refine join (n:=24) (m:=216) (segment h15_182 (by rfl)) ?_
  refine join (n:=24) (m:=192) (segment h15_183 (by rfl)) ?_
  refine join (n:=24) (m:=168) (segment h15_184 (by rfl)) ?_
  refine join (n:=24) (m:=144) (segment h15_185 (by rfl)) ?_
  refine join (n:=24) (m:=120) (segment h15_186 (by rfl)) ?_
  refine join (n:=24) (m:=96) (segment h15_187 (by rfl)) ?_
  refine join (n:=24) (m:=72) (segment h15_188 (by rfl)) ?_
  refine join (n:=24) (m:=48) (segment h15_189 (by rfl)) ?_
  refine join (n:=24) (m:=24) (segment h15_190 (by rfl)) ?_
  exact segment h15_191 (by rfl)

private theorem block16 : Segment 288 c16_192 c16_204 := by
  refine join (n:=24) (m:=264) (segment h16_192 (by rfl)) ?_
  refine join (n:=24) (m:=240) (segment h16_193 (by rfl)) ?_
  refine join (n:=24) (m:=216) (segment h16_194 (by rfl)) ?_
  refine join (n:=24) (m:=192) (segment h16_195 (by rfl)) ?_
  refine join (n:=24) (m:=168) (segment h16_196 (by rfl)) ?_
  refine join (n:=24) (m:=144) (segment h16_197 (by rfl)) ?_
  refine join (n:=24) (m:=120) (segment h16_198 (by rfl)) ?_
  refine join (n:=24) (m:=96) (segment h16_199 (by rfl)) ?_
  refine join (n:=24) (m:=72) (segment h16_200 (by rfl)) ?_
  refine join (n:=24) (m:=48) (segment h16_201 (by rfl)) ?_
  refine join (n:=24) (m:=24) (segment h16_202 (by rfl)) ?_
  exact segment h16_203 (by rfl)

private theorem block17 : Segment 63 c17_204 c17_207 := by
  refine join (n:=24) (m:=39) (segment h17_204 (by rfl)) ?_
  refine join (n:=24) (m:=15) (segment h17_205 (by rfl)) ?_
  exact segment h17_206 (by rfl)

theorem complete : Segment 4959 concreteEntry finalFFT := by
  refine join (n:=288) (m:=4671) block0 ?_
  refine join (n:=288) (m:=4383) block1 ?_
  refine join (n:=288) (m:=4095) block2 ?_
  refine join (n:=288) (m:=3807) block3 ?_
  refine join (n:=288) (m:=3519) block4 ?_
  refine join (n:=288) (m:=3231) block5 ?_
  refine join (n:=288) (m:=2943) block6 ?_
  refine join (n:=288) (m:=2655) block7 ?_
  refine join (n:=288) (m:=2367) block8 ?_
  refine join (n:=288) (m:=2079) block9 ?_
  refine join (n:=288) (m:=1791) block10 ?_
  refine join (n:=288) (m:=1503) block11 ?_
  refine join (n:=288) (m:=1215) block12 ?_
  refine join (n:=288) (m:=927) block13 ?_
  refine join (n:=288) (m:=639) block14 ?_
  refine join (n:=288) (m:=351) block15 ?_
  refine join (n:=288) (m:=63) block16 ?_
  exact block17

theorem source_first : First (FFT.step vectorLayout sourceTable) (FFT.valid vectorLayout sourceTable)
    boundary 4959 concreteEntry finalFFT := by
  rw [checkedTable]
  exact complete (m:=0) (.hit _ strictFFTValues.1)

end OriginalClosure.VectorFirst
