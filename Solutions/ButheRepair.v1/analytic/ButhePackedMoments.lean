/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import RamanujanPV.PackedSieveByteWidth
import RamanujanPV.PackedSieveCorrect
import Lean.Data.RArray

/-! Generic packed-sieve first moments. These kernel arithmetic refinements do
not alone establish source-first PV; the actual C loop is linked separately. -/
namespace ButheRepair.PackedMoments
open Finset RamanujanPV.PackedSieveKernel RamanujanPV.PackedSieveByteCount
open RamanujanPV.PackedSieveByteWidth RamanujanPV.PackedSieveCorrect
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def byteMomentTable : Lean.RArray Nat := (.branch 128 (.branch 64 (.branch 32 (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 0) (.leaf 0)) (.branch 3 (.leaf 1) (.leaf 1))) (.branch 6 (.branch 5 (.leaf 2) (.leaf 2)) (.branch 7 (.leaf 3) (.leaf 3)))) (.branch 12 (.branch 10 (.branch 9 (.leaf 3) (.leaf 3)) (.branch 11 (.leaf 4) (.leaf 4))) (.branch 14 (.branch 13 (.leaf 5) (.leaf 5)) (.branch 15 (.leaf 6) (.leaf 6))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf 4) (.leaf 4)) (.branch 19 (.leaf 5) (.leaf 5))) (.branch 22 (.branch 21 (.leaf 6) (.leaf 6)) (.branch 23 (.leaf 7) (.leaf 7)))) (.branch 28 (.branch 26 (.branch 25 (.leaf 7) (.leaf 7)) (.branch 27 (.leaf 8) (.leaf 8))) (.branch 30 (.branch 29 (.leaf 9) (.leaf 9)) (.branch 31 (.leaf 10) (.leaf 10)))))) (.branch 48 (.branch 40 (.branch 36 (.branch 34 (.branch 33 (.leaf 5) (.leaf 5)) (.branch 35 (.leaf 6) (.leaf 6))) (.branch 38 (.branch 37 (.leaf 7) (.leaf 7)) (.branch 39 (.leaf 8) (.leaf 8)))) (.branch 44 (.branch 42 (.branch 41 (.leaf 8) (.leaf 8)) (.branch 43 (.leaf 9) (.leaf 9))) (.branch 46 (.branch 45 (.leaf 10) (.leaf 10)) (.branch 47 (.leaf 11) (.leaf 11))))) (.branch 56 (.branch 52 (.branch 50 (.branch 49 (.leaf 9) (.leaf 9)) (.branch 51 (.leaf 10) (.leaf 10))) (.branch 54 (.branch 53 (.leaf 11) (.leaf 11)) (.branch 55 (.leaf 12) (.leaf 12)))) (.branch 60 (.branch 58 (.branch 57 (.leaf 12) (.leaf 12)) (.branch 59 (.leaf 13) (.leaf 13))) (.branch 62 (.branch 61 (.leaf 14) (.leaf 14)) (.branch 63 (.leaf 15) (.leaf 15))))))) (.branch 96 (.branch 80 (.branch 72 (.branch 68 (.branch 66 (.branch 65 (.leaf 6) (.leaf 6)) (.branch 67 (.leaf 7) (.leaf 7))) (.branch 70 (.branch 69 (.leaf 8) (.leaf 8)) (.branch 71 (.leaf 9) (.leaf 9)))) (.branch 76 (.branch 74 (.branch 73 (.leaf 9) (.leaf 9)) (.branch 75 (.leaf 10) (.leaf 10))) (.branch 78 (.branch 77 (.leaf 11) (.leaf 11)) (.branch 79 (.leaf 12) (.leaf 12))))) (.branch 88 (.branch 84 (.branch 82 (.branch 81 (.leaf 10) (.leaf 10)) (.branch 83 (.leaf 11) (.leaf 11))) (.branch 86 (.branch 85 (.leaf 12) (.leaf 12)) (.branch 87 (.leaf 13) (.leaf 13)))) (.branch 92 (.branch 90 (.branch 89 (.leaf 13) (.leaf 13)) (.branch 91 (.leaf 14) (.leaf 14))) (.branch 94 (.branch 93 (.leaf 15) (.leaf 15)) (.branch 95 (.leaf 16) (.leaf 16)))))) (.branch 112 (.branch 104 (.branch 100 (.branch 98 (.branch 97 (.leaf 11) (.leaf 11)) (.branch 99 (.leaf 12) (.leaf 12))) (.branch 102 (.branch 101 (.leaf 13) (.leaf 13)) (.branch 103 (.leaf 14) (.leaf 14)))) (.branch 108 (.branch 106 (.branch 105 (.leaf 14) (.leaf 14)) (.branch 107 (.leaf 15) (.leaf 15))) (.branch 110 (.branch 109 (.leaf 16) (.leaf 16)) (.branch 111 (.leaf 17) (.leaf 17))))) (.branch 120 (.branch 116 (.branch 114 (.branch 113 (.leaf 15) (.leaf 15)) (.branch 115 (.leaf 16) (.leaf 16))) (.branch 118 (.branch 117 (.leaf 17) (.leaf 17)) (.branch 119 (.leaf 18) (.leaf 18)))) (.branch 124 (.branch 122 (.branch 121 (.leaf 18) (.leaf 18)) (.branch 123 (.leaf 19) (.leaf 19))) (.branch 126 (.branch 125 (.leaf 20) (.leaf 20)) (.branch 127 (.leaf 21) (.leaf 21)))))))) (.branch 192 (.branch 160 (.branch 144 (.branch 136 (.branch 132 (.branch 130 (.branch 129 (.leaf 7) (.leaf 7)) (.branch 131 (.leaf 8) (.leaf 8))) (.branch 134 (.branch 133 (.leaf 9) (.leaf 9)) (.branch 135 (.leaf 10) (.leaf 10)))) (.branch 140 (.branch 138 (.branch 137 (.leaf 10) (.leaf 10)) (.branch 139 (.leaf 11) (.leaf 11))) (.branch 142 (.branch 141 (.leaf 12) (.leaf 12)) (.branch 143 (.leaf 13) (.leaf 13))))) (.branch 152 (.branch 148 (.branch 146 (.branch 145 (.leaf 11) (.leaf 11)) (.branch 147 (.leaf 12) (.leaf 12))) (.branch 150 (.branch 149 (.leaf 13) (.leaf 13)) (.branch 151 (.leaf 14) (.leaf 14)))) (.branch 156 (.branch 154 (.branch 153 (.leaf 14) (.leaf 14)) (.branch 155 (.leaf 15) (.leaf 15))) (.branch 158 (.branch 157 (.leaf 16) (.leaf 16)) (.branch 159 (.leaf 17) (.leaf 17)))))) (.branch 176 (.branch 168 (.branch 164 (.branch 162 (.branch 161 (.leaf 12) (.leaf 12)) (.branch 163 (.leaf 13) (.leaf 13))) (.branch 166 (.branch 165 (.leaf 14) (.leaf 14)) (.branch 167 (.leaf 15) (.leaf 15)))) (.branch 172 (.branch 170 (.branch 169 (.leaf 15) (.leaf 15)) (.branch 171 (.leaf 16) (.leaf 16))) (.branch 174 (.branch 173 (.leaf 17) (.leaf 17)) (.branch 175 (.leaf 18) (.leaf 18))))) (.branch 184 (.branch 180 (.branch 178 (.branch 177 (.leaf 16) (.leaf 16)) (.branch 179 (.leaf 17) (.leaf 17))) (.branch 182 (.branch 181 (.leaf 18) (.leaf 18)) (.branch 183 (.leaf 19) (.leaf 19)))) (.branch 188 (.branch 186 (.branch 185 (.leaf 19) (.leaf 19)) (.branch 187 (.leaf 20) (.leaf 20))) (.branch 190 (.branch 189 (.leaf 21) (.leaf 21)) (.branch 191 (.leaf 22) (.leaf 22))))))) (.branch 224 (.branch 208 (.branch 200 (.branch 196 (.branch 194 (.branch 193 (.leaf 13) (.leaf 13)) (.branch 195 (.leaf 14) (.leaf 14))) (.branch 198 (.branch 197 (.leaf 15) (.leaf 15)) (.branch 199 (.leaf 16) (.leaf 16)))) (.branch 204 (.branch 202 (.branch 201 (.leaf 16) (.leaf 16)) (.branch 203 (.leaf 17) (.leaf 17))) (.branch 206 (.branch 205 (.leaf 18) (.leaf 18)) (.branch 207 (.leaf 19) (.leaf 19))))) (.branch 216 (.branch 212 (.branch 210 (.branch 209 (.leaf 17) (.leaf 17)) (.branch 211 (.leaf 18) (.leaf 18))) (.branch 214 (.branch 213 (.leaf 19) (.leaf 19)) (.branch 215 (.leaf 20) (.leaf 20)))) (.branch 220 (.branch 218 (.branch 217 (.leaf 20) (.leaf 20)) (.branch 219 (.leaf 21) (.leaf 21))) (.branch 222 (.branch 221 (.leaf 22) (.leaf 22)) (.branch 223 (.leaf 23) (.leaf 23)))))) (.branch 240 (.branch 232 (.branch 228 (.branch 226 (.branch 225 (.leaf 18) (.leaf 18)) (.branch 227 (.leaf 19) (.leaf 19))) (.branch 230 (.branch 229 (.leaf 20) (.leaf 20)) (.branch 231 (.leaf 21) (.leaf 21)))) (.branch 236 (.branch 234 (.branch 233 (.leaf 21) (.leaf 21)) (.branch 235 (.leaf 22) (.leaf 22))) (.branch 238 (.branch 237 (.leaf 23) (.leaf 23)) (.branch 239 (.leaf 24) (.leaf 24))))) (.branch 248 (.branch 244 (.branch 242 (.branch 241 (.leaf 22) (.leaf 22)) (.branch 243 (.leaf 23) (.leaf 23))) (.branch 246 (.branch 245 (.leaf 24) (.leaf 24)) (.branch 247 (.leaf 25) (.leaf 25)))) (.branch 252 (.branch 250 (.branch 249 (.leaf 25) (.leaf 25)) (.branch 251 (.leaf 26) (.leaf 26))) (.branch 254 (.branch 253 (.leaf 27) (.leaf 27)) (.branch 255 (.leaf 28) (.leaf 28)))))))))

def lowMoment (width bits : Nat) : Nat :=
  ∑ i ∈ range width, if bits.testBit i then i else 0

theorem byteMomentTable_correct (b : Nat) (hb : b < 256) :
    byteMomentTable.get b = lowMoment 8 b := by
  interval_cases b <;> decide +kernel

/-- Offset is the mathematical value of bit0; each recursive byte adds8. -/
def byteWeighted : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, bits, offset =>
      let b := bits % 256
      offset * byteTable.get b + byteMomentTable.get b +
        byteWeighted k (bits / 256) (offset + 8)

def packedSummary (lo count : Nat) : Nat :=
  let bits := primeBits lo count
  let bytes := (count + 7) / 8
  byteCount bytes bits * 100000000000000 + byteWeighted bytes bits lo

end ButheRepair.PackedMoments
