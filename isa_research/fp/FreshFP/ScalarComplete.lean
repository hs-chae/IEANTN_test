import FreshFP.ScalarCertificates.Block0
import FreshFP.ScalarCertificates.Block1
import FreshFP.ScalarCertificates.Block2
import FreshFP.ScalarCertificates.Block3
import FreshFP.ScalarCertificates.Block4
import FreshFP.ScalarCertificates.Block5
import FreshFP.ScalarCertificates.Block6
import FreshFP.ScalarCertificates.Block7
import FreshFP.ScalarCertificates.Block8
import FreshFP.ScalarCertificates.Block9
import FreshFP.ScalarCertificates.Block10
import FreshFP.ScalarCertificates.Block11
import FreshFP.ScalarCertificates.Block12
import FreshFP.ScalarCertificates.Block13
import FreshFP.ScalarCertificates.Block14
import FreshFP.ScalarCertificates.Block15
import FreshFP.ScalarCertificates.Block16
import FreshFP.ScalarCertificates.Block17
import FreshFP.ScalarCertificates.Block18
import FreshFP.ScalarStop
import FreshFP.FFTReplay
import FreshFP.FftwImage

namespace FreshFP.Scalar
open FreshFP.FFTCore

set_option maxRecDepth 131072
set_option maxHeartbeats 0

private abbrev appendTrace := appendTraceIn layout

private theorem batch0 : traceIn layout scalarTable 288 c0_0 = some c0_12 := by
  refine appendTrace _ 24 264 _ _ _ h0_0 ?_
  refine appendTrace _ 24 240 _ _ _ h0_1 ?_
  refine appendTrace _ 24 216 _ _ _ h0_2 ?_
  refine appendTrace _ 24 192 _ _ _ h0_3 ?_
  refine appendTrace _ 24 168 _ _ _ h0_4 ?_
  refine appendTrace _ 24 144 _ _ _ h0_5 ?_
  refine appendTrace _ 24 120 _ _ _ h0_6 ?_
  refine appendTrace _ 24 96 _ _ _ h0_7 ?_
  refine appendTrace _ 24 72 _ _ _ h0_8 ?_
  refine appendTrace _ 24 48 _ _ _ h0_9 ?_
  refine appendTrace _ 24 24 _ _ _ h0_10 ?_
  exact h0_11

private theorem batch1 : traceIn layout scalarTable 288 c1_12 = some c1_24 := by
  refine appendTrace _ 24 264 _ _ _ h1_12 ?_
  refine appendTrace _ 24 240 _ _ _ h1_13 ?_
  refine appendTrace _ 24 216 _ _ _ h1_14 ?_
  refine appendTrace _ 24 192 _ _ _ h1_15 ?_
  refine appendTrace _ 24 168 _ _ _ h1_16 ?_
  refine appendTrace _ 24 144 _ _ _ h1_17 ?_
  refine appendTrace _ 24 120 _ _ _ h1_18 ?_
  refine appendTrace _ 24 96 _ _ _ h1_19 ?_
  refine appendTrace _ 24 72 _ _ _ h1_20 ?_
  refine appendTrace _ 24 48 _ _ _ h1_21 ?_
  refine appendTrace _ 24 24 _ _ _ h1_22 ?_
  exact h1_23

private theorem batch2 : traceIn layout scalarTable 288 c2_24 = some c2_36 := by
  refine appendTrace _ 24 264 _ _ _ h2_24 ?_
  refine appendTrace _ 24 240 _ _ _ h2_25 ?_
  refine appendTrace _ 24 216 _ _ _ h2_26 ?_
  refine appendTrace _ 24 192 _ _ _ h2_27 ?_
  refine appendTrace _ 24 168 _ _ _ h2_28 ?_
  refine appendTrace _ 24 144 _ _ _ h2_29 ?_
  refine appendTrace _ 24 120 _ _ _ h2_30 ?_
  refine appendTrace _ 24 96 _ _ _ h2_31 ?_
  refine appendTrace _ 24 72 _ _ _ h2_32 ?_
  refine appendTrace _ 24 48 _ _ _ h2_33 ?_
  refine appendTrace _ 24 24 _ _ _ h2_34 ?_
  exact h2_35

private theorem batch3 : traceIn layout scalarTable 288 c3_36 = some c3_48 := by
  refine appendTrace _ 24 264 _ _ _ h3_36 ?_
  refine appendTrace _ 24 240 _ _ _ h3_37 ?_
  refine appendTrace _ 24 216 _ _ _ h3_38 ?_
  refine appendTrace _ 24 192 _ _ _ h3_39 ?_
  refine appendTrace _ 24 168 _ _ _ h3_40 ?_
  refine appendTrace _ 24 144 _ _ _ h3_41 ?_
  refine appendTrace _ 24 120 _ _ _ h3_42 ?_
  refine appendTrace _ 24 96 _ _ _ h3_43 ?_
  refine appendTrace _ 24 72 _ _ _ h3_44 ?_
  refine appendTrace _ 24 48 _ _ _ h3_45 ?_
  refine appendTrace _ 24 24 _ _ _ h3_46 ?_
  exact h3_47

private theorem batch4 : traceIn layout scalarTable 288 c4_48 = some c4_60 := by
  refine appendTrace _ 24 264 _ _ _ h4_48 ?_
  refine appendTrace _ 24 240 _ _ _ h4_49 ?_
  refine appendTrace _ 24 216 _ _ _ h4_50 ?_
  refine appendTrace _ 24 192 _ _ _ h4_51 ?_
  refine appendTrace _ 24 168 _ _ _ h4_52 ?_
  refine appendTrace _ 24 144 _ _ _ h4_53 ?_
  refine appendTrace _ 24 120 _ _ _ h4_54 ?_
  refine appendTrace _ 24 96 _ _ _ h4_55 ?_
  refine appendTrace _ 24 72 _ _ _ h4_56 ?_
  refine appendTrace _ 24 48 _ _ _ h4_57 ?_
  refine appendTrace _ 24 24 _ _ _ h4_58 ?_
  exact h4_59

private theorem batch5 : traceIn layout scalarTable 288 c5_60 = some c5_72 := by
  refine appendTrace _ 24 264 _ _ _ h5_60 ?_
  refine appendTrace _ 24 240 _ _ _ h5_61 ?_
  refine appendTrace _ 24 216 _ _ _ h5_62 ?_
  refine appendTrace _ 24 192 _ _ _ h5_63 ?_
  refine appendTrace _ 24 168 _ _ _ h5_64 ?_
  refine appendTrace _ 24 144 _ _ _ h5_65 ?_
  refine appendTrace _ 24 120 _ _ _ h5_66 ?_
  refine appendTrace _ 24 96 _ _ _ h5_67 ?_
  refine appendTrace _ 24 72 _ _ _ h5_68 ?_
  refine appendTrace _ 24 48 _ _ _ h5_69 ?_
  refine appendTrace _ 24 24 _ _ _ h5_70 ?_
  exact h5_71

private theorem batch6 : traceIn layout scalarTable 288 c6_72 = some c6_84 := by
  refine appendTrace _ 24 264 _ _ _ h6_72 ?_
  refine appendTrace _ 24 240 _ _ _ h6_73 ?_
  refine appendTrace _ 24 216 _ _ _ h6_74 ?_
  refine appendTrace _ 24 192 _ _ _ h6_75 ?_
  refine appendTrace _ 24 168 _ _ _ h6_76 ?_
  refine appendTrace _ 24 144 _ _ _ h6_77 ?_
  refine appendTrace _ 24 120 _ _ _ h6_78 ?_
  refine appendTrace _ 24 96 _ _ _ h6_79 ?_
  refine appendTrace _ 24 72 _ _ _ h6_80 ?_
  refine appendTrace _ 24 48 _ _ _ h6_81 ?_
  refine appendTrace _ 24 24 _ _ _ h6_82 ?_
  exact h6_83

private theorem batch7 : traceIn layout scalarTable 288 c7_84 = some c7_96 := by
  refine appendTrace _ 24 264 _ _ _ h7_84 ?_
  refine appendTrace _ 24 240 _ _ _ h7_85 ?_
  refine appendTrace _ 24 216 _ _ _ h7_86 ?_
  refine appendTrace _ 24 192 _ _ _ h7_87 ?_
  refine appendTrace _ 24 168 _ _ _ h7_88 ?_
  refine appendTrace _ 24 144 _ _ _ h7_89 ?_
  refine appendTrace _ 24 120 _ _ _ h7_90 ?_
  refine appendTrace _ 24 96 _ _ _ h7_91 ?_
  refine appendTrace _ 24 72 _ _ _ h7_92 ?_
  refine appendTrace _ 24 48 _ _ _ h7_93 ?_
  refine appendTrace _ 24 24 _ _ _ h7_94 ?_
  exact h7_95

private theorem batch8 : traceIn layout scalarTable 288 c8_96 = some c8_108 := by
  refine appendTrace _ 24 264 _ _ _ h8_96 ?_
  refine appendTrace _ 24 240 _ _ _ h8_97 ?_
  refine appendTrace _ 24 216 _ _ _ h8_98 ?_
  refine appendTrace _ 24 192 _ _ _ h8_99 ?_
  refine appendTrace _ 24 168 _ _ _ h8_100 ?_
  refine appendTrace _ 24 144 _ _ _ h8_101 ?_
  refine appendTrace _ 24 120 _ _ _ h8_102 ?_
  refine appendTrace _ 24 96 _ _ _ h8_103 ?_
  refine appendTrace _ 24 72 _ _ _ h8_104 ?_
  refine appendTrace _ 24 48 _ _ _ h8_105 ?_
  refine appendTrace _ 24 24 _ _ _ h8_106 ?_
  exact h8_107

private theorem batch9 : traceIn layout scalarTable 288 c9_108 = some c9_120 := by
  refine appendTrace _ 24 264 _ _ _ h9_108 ?_
  refine appendTrace _ 24 240 _ _ _ h9_109 ?_
  refine appendTrace _ 24 216 _ _ _ h9_110 ?_
  refine appendTrace _ 24 192 _ _ _ h9_111 ?_
  refine appendTrace _ 24 168 _ _ _ h9_112 ?_
  refine appendTrace _ 24 144 _ _ _ h9_113 ?_
  refine appendTrace _ 24 120 _ _ _ h9_114 ?_
  refine appendTrace _ 24 96 _ _ _ h9_115 ?_
  refine appendTrace _ 24 72 _ _ _ h9_116 ?_
  refine appendTrace _ 24 48 _ _ _ h9_117 ?_
  refine appendTrace _ 24 24 _ _ _ h9_118 ?_
  exact h9_119

private theorem batch10 : traceIn layout scalarTable 288 c10_120 = some c10_132 := by
  refine appendTrace _ 24 264 _ _ _ h10_120 ?_
  refine appendTrace _ 24 240 _ _ _ h10_121 ?_
  refine appendTrace _ 24 216 _ _ _ h10_122 ?_
  refine appendTrace _ 24 192 _ _ _ h10_123 ?_
  refine appendTrace _ 24 168 _ _ _ h10_124 ?_
  refine appendTrace _ 24 144 _ _ _ h10_125 ?_
  refine appendTrace _ 24 120 _ _ _ h10_126 ?_
  refine appendTrace _ 24 96 _ _ _ h10_127 ?_
  refine appendTrace _ 24 72 _ _ _ h10_128 ?_
  refine appendTrace _ 24 48 _ _ _ h10_129 ?_
  refine appendTrace _ 24 24 _ _ _ h10_130 ?_
  exact h10_131

private theorem batch11 : traceIn layout scalarTable 288 c11_132 = some c11_144 := by
  refine appendTrace _ 24 264 _ _ _ h11_132 ?_
  refine appendTrace _ 24 240 _ _ _ h11_133 ?_
  refine appendTrace _ 24 216 _ _ _ h11_134 ?_
  refine appendTrace _ 24 192 _ _ _ h11_135 ?_
  refine appendTrace _ 24 168 _ _ _ h11_136 ?_
  refine appendTrace _ 24 144 _ _ _ h11_137 ?_
  refine appendTrace _ 24 120 _ _ _ h11_138 ?_
  refine appendTrace _ 24 96 _ _ _ h11_139 ?_
  refine appendTrace _ 24 72 _ _ _ h11_140 ?_
  refine appendTrace _ 24 48 _ _ _ h11_141 ?_
  refine appendTrace _ 24 24 _ _ _ h11_142 ?_
  exact h11_143

private theorem batch12 : traceIn layout scalarTable 288 c12_144 = some c12_156 := by
  refine appendTrace _ 24 264 _ _ _ h12_144 ?_
  refine appendTrace _ 24 240 _ _ _ h12_145 ?_
  refine appendTrace _ 24 216 _ _ _ h12_146 ?_
  refine appendTrace _ 24 192 _ _ _ h12_147 ?_
  refine appendTrace _ 24 168 _ _ _ h12_148 ?_
  refine appendTrace _ 24 144 _ _ _ h12_149 ?_
  refine appendTrace _ 24 120 _ _ _ h12_150 ?_
  refine appendTrace _ 24 96 _ _ _ h12_151 ?_
  refine appendTrace _ 24 72 _ _ _ h12_152 ?_
  refine appendTrace _ 24 48 _ _ _ h12_153 ?_
  refine appendTrace _ 24 24 _ _ _ h12_154 ?_
  exact h12_155

private theorem batch13 : traceIn layout scalarTable 288 c13_156 = some c13_168 := by
  refine appendTrace _ 24 264 _ _ _ h13_156 ?_
  refine appendTrace _ 24 240 _ _ _ h13_157 ?_
  refine appendTrace _ 24 216 _ _ _ h13_158 ?_
  refine appendTrace _ 24 192 _ _ _ h13_159 ?_
  refine appendTrace _ 24 168 _ _ _ h13_160 ?_
  refine appendTrace _ 24 144 _ _ _ h13_161 ?_
  refine appendTrace _ 24 120 _ _ _ h13_162 ?_
  refine appendTrace _ 24 96 _ _ _ h13_163 ?_
  refine appendTrace _ 24 72 _ _ _ h13_164 ?_
  refine appendTrace _ 24 48 _ _ _ h13_165 ?_
  refine appendTrace _ 24 24 _ _ _ h13_166 ?_
  exact h13_167

private theorem batch14 : traceIn layout scalarTable 288 c14_168 = some c14_180 := by
  refine appendTrace _ 24 264 _ _ _ h14_168 ?_
  refine appendTrace _ 24 240 _ _ _ h14_169 ?_
  refine appendTrace _ 24 216 _ _ _ h14_170 ?_
  refine appendTrace _ 24 192 _ _ _ h14_171 ?_
  refine appendTrace _ 24 168 _ _ _ h14_172 ?_
  refine appendTrace _ 24 144 _ _ _ h14_173 ?_
  refine appendTrace _ 24 120 _ _ _ h14_174 ?_
  refine appendTrace _ 24 96 _ _ _ h14_175 ?_
  refine appendTrace _ 24 72 _ _ _ h14_176 ?_
  refine appendTrace _ 24 48 _ _ _ h14_177 ?_
  refine appendTrace _ 24 24 _ _ _ h14_178 ?_
  exact h14_179

private theorem batch15 : traceIn layout scalarTable 288 c15_180 = some c15_192 := by
  refine appendTrace _ 24 264 _ _ _ h15_180 ?_
  refine appendTrace _ 24 240 _ _ _ h15_181 ?_
  refine appendTrace _ 24 216 _ _ _ h15_182 ?_
  refine appendTrace _ 24 192 _ _ _ h15_183 ?_
  refine appendTrace _ 24 168 _ _ _ h15_184 ?_
  refine appendTrace _ 24 144 _ _ _ h15_185 ?_
  refine appendTrace _ 24 120 _ _ _ h15_186 ?_
  refine appendTrace _ 24 96 _ _ _ h15_187 ?_
  refine appendTrace _ 24 72 _ _ _ h15_188 ?_
  refine appendTrace _ 24 48 _ _ _ h15_189 ?_
  refine appendTrace _ 24 24 _ _ _ h15_190 ?_
  exact h15_191

private theorem batch16 : traceIn layout scalarTable 288 c16_192 = some c16_204 := by
  refine appendTrace _ 24 264 _ _ _ h16_192 ?_
  refine appendTrace _ 24 240 _ _ _ h16_193 ?_
  refine appendTrace _ 24 216 _ _ _ h16_194 ?_
  refine appendTrace _ 24 192 _ _ _ h16_195 ?_
  refine appendTrace _ 24 168 _ _ _ h16_196 ?_
  refine appendTrace _ 24 144 _ _ _ h16_197 ?_
  refine appendTrace _ 24 120 _ _ _ h16_198 ?_
  refine appendTrace _ 24 96 _ _ _ h16_199 ?_
  refine appendTrace _ 24 72 _ _ _ h16_200 ?_
  refine appendTrace _ 24 48 _ _ _ h16_201 ?_
  refine appendTrace _ 24 24 _ _ _ h16_202 ?_
  exact h16_203

private theorem batch17 : traceIn layout scalarTable 288 c17_204 = some c17_216 := by
  refine appendTrace _ 24 264 _ _ _ h17_204 ?_
  refine appendTrace _ 24 240 _ _ _ h17_205 ?_
  refine appendTrace _ 24 216 _ _ _ h17_206 ?_
  refine appendTrace _ 24 192 _ _ _ h17_207 ?_
  refine appendTrace _ 24 168 _ _ _ h17_208 ?_
  refine appendTrace _ 24 144 _ _ _ h17_209 ?_
  refine appendTrace _ 24 120 _ _ _ h17_210 ?_
  refine appendTrace _ 24 96 _ _ _ h17_211 ?_
  refine appendTrace _ 24 72 _ _ _ h17_212 ?_
  refine appendTrace _ 24 48 _ _ _ h17_213 ?_
  refine appendTrace _ 24 24 _ _ _ h17_214 ?_
  exact h17_215

private theorem batch18 : traceIn layout scalarTable 211 c18_216 = some c18_225 := by
  refine appendTrace _ 24 187 _ _ _ h18_216 ?_
  refine appendTrace _ 24 163 _ _ _ h18_217 ?_
  refine appendTrace _ 24 139 _ _ _ h18_218 ?_
  refine appendTrace _ 24 115 _ _ _ h18_219 ?_
  refine appendTrace _ 24 91 _ _ _ h18_220 ?_
  refine appendTrace _ 24 67 _ _ _ h18_221 ?_
  refine appendTrace _ 24 43 _ _ _ h18_222 ?_
  refine appendTrace _ 24 19 _ _ _ h18_223 ?_
  exact h18_224

def scalarFinal := c18_225

theorem scalarTrace : traceIn layout ops 5395 Scalar.start = some scalarFinal := by
  rw [checkedTable]
  refine appendTrace _ 288 5107 _ _ _ batch0 ?_
  refine appendTrace _ 288 4819 _ _ _ batch1 ?_
  refine appendTrace _ 288 4531 _ _ _ batch2 ?_
  refine appendTrace _ 288 4243 _ _ _ batch3 ?_
  refine appendTrace _ 288 3955 _ _ _ batch4 ?_
  refine appendTrace _ 288 3667 _ _ _ batch5 ?_
  refine appendTrace _ 288 3379 _ _ _ batch6 ?_
  refine appendTrace _ 288 3091 _ _ _ batch7 ?_
  refine appendTrace _ 288 2803 _ _ _ batch8 ?_
  refine appendTrace _ 288 2515 _ _ _ batch9 ?_
  refine appendTrace _ 288 2227 _ _ _ batch10 ?_
  refine appendTrace _ 288 1939 _ _ _ batch11 ?_
  refine appendTrace _ 288 1651 _ _ _ batch12 ?_
  refine appendTrace _ 288 1363 _ _ _ batch13 ?_
  refine appendTrace _ 288 1075 _ _ _ batch14 ?_
  refine appendTrace _ 288 787 _ _ _ batch15 ?_
  refine appendTrace _ 288 499 _ _ _ batch16 ?_
  refine appendTrace _ 288 211 _ _ _ batch17 ?_
  exact batch18

theorem scalarFirstReturn : runUntil ops 5395 Scalar.start = some scalarFinal := by
  apply trace_first _ _ _ _ scalarTrace (by decide)
  intro u hu
  have hmiss : scalarTable[(returnTo-layout.im.textBase).toNat/4]? = none := by decide
  simp [tickIn, hu, checkedTable, hmiss]

theorem scalarCoefficients :
    scalarFinal.pc = returnTo ∧ scalarFinal.fpsr = 16 ∧
    (List.range 17).mapM (readWord scalarFinal) = some fftwExpected.toList := by decide +kernel

theorem scalarPreservesABI :
    scalarFinal.x[31]! = callerSP ∧
    (∀ i : Fin 11, scalarFinal.x[19+i.val]! = Scalar.start.x[19+i.val]!) ∧
    (∀ i : Fin 8, scalarFinal.lo[8+i.val]! = Scalar.start.lo[8+i.val]!) := by decide +kernel

end FreshFP.Scalar
